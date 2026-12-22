-- Local: Read back structural MIR embeddings and execute linked Rattle bodies.
import Rust.Proofs.Embedding.Structural
import Rust

namespace Tests.Rust.Embedding
open Miri.MIR Rust.Structural Rattle
open _root_.Rust.Embedding (graph lastCall readRows sourceGraph)

example (e : Interface) (b : Miri.MIR.Body) (h : runtime b = true)
    : (embed e b).bind graph = some (sourceGraph b) :=
  read_embedding e b h

example : Rust.Correctness.CrateEmbedding := crate_embedding
example : Rust.Correctness.LoweringErasures := lowering_erasures

private def info : SourceInfo := ⟨⟨0⟩,0⟩

private def bb (t : TerminatorKind) (ss : Array Statement := #[]) (clean := false)
    : BasicBlock :=
  ⟨ss,⟨info,t⟩,clean⟩

private def lit (n ty : Nat) : Operand :=
  .Constant ⟨⟨0⟩,none,.Val (.Scalar (.Int n 1)) ty⟩

private def arg : Operand := .Copy ⟨1,#[]⟩
private def fnItem : Operand := .Constant ⟨⟨0⟩,none,.Val .ZeroSized 2⟩

private def invoke (n : Nat) :=
  TerminatorKind.Call fnItem #[⟨⟨0⟩,lit n 1⟩] ⟨0,#[]⟩ (some 4) (.Cleanup 5) .Normal ⟨0⟩

private def give (v : Operand) : Statement := ⟨info,.Assign ⟨0,#[]⟩ (.Use v .Yes)⟩

-- The third switch arm shares a successor. The seventh block is an
-- unreachable self-loop. Neither may disappear from the graph.
private def caller : Body :=
  ⟨
    .Runtime .Optimized,
    1,
    none,
    #[0,0],
    #[
      bb (.SwitchInt arg ⟨#[.Case 0 1,.Case 1 2,.Case 2 2],3⟩),
      bb (invoke 1),
      bb (.Goto 4 #[]) #[give (.Move ⟨1,#[]⟩)],
      bb (invoke 0),
      bb .Return,
      bb .UnwindResume #[] true,
      bb (.Goto 6 #[])
    ]
  ⟩

private def callee : Body :=
  ⟨
    .Runtime .Optimized,
    1,
    none,
    #[0,1],
    #[
      bb (.Assert arg true .NullPointerDereference 1 .Continue),
      bb .Return #[give (lit 42 0)]
    ]
  ⟩

private def crate : Rust.MIR.Crate :=
  #[
    ⟨"caller",0,#[.int .u8,.bool,.fnDef (.direct 1 [])],caller,#[]⟩,
    ⟨"callee",0,#[.int .u8,.bool],callee,#[]⟩
  ]

private def env (i : Nat) : Interface where
  first := 2
  table :=
    ⟨[],[],[],[.scalar (.int .u8),.scalar .bool,.scalar (.int .u32),.named 50 ⟨[],[0]⟩],4⟩
  word := 2
  wordType := rfl
  result := 3
  ty := fun t => t
  tempType :=
    fun k =>
      match k.port with
      | .status => 3
      | .input _ =>
          if (i == 0 && (k.atSite.block == 1 || k.atSite.block == 3))
              || (i == 1 && k.atSite.block == 0) then
            1
          else
            0
      | _ => 0
  projectionType := fun _ _ => 0
  repeatCount := fun n => n
  staticId := fun n => n
  checks := fun _ => false
  boolean := 1
  float := fun _ => false
  primitive := fun _ _ => .direct 70 ⟨[],[]⟩
  resolve := fun _ _ => some (.direct 1 ⟨[],[]⟩)

#guard runtime caller && runtime callee
#guard
  (embed (env 0) caller).bind graph
  == some
      [
        (
          0,[
            .switch,
            .arm [0],
            .jump 1,
            .arm [1],
            .jump 2,
            .arm [2],
            .jump 2,
            .otherwise,
            .jump 3
          ]
        ),
        (1,[.switch,.arm [1],.jump 4,.otherwise,.jump 5]),(2,[.jump 4]),
        (3,[.switch,.arm [1],.jump 4,.otherwise,.jump 5]),
        (4,[.report]),(5,[.report]),(6,[.jump 6])
      ]

private def run (n : Nat) : Option Machine.Outcome := do
  let m ← embedCrate crate env
  let [some f,some g] := m.lower | none
  let mir : Rattle.MIR :=
    ⟨
      none,
      ⟨128⟩,
      none,[⟨0,"caller",f⟩,⟨1,"callee",g⟩],
      [⟨50,"Option",.type_definition Rust.Translation.optionDef⟩],[]
    ⟩
  let (outcome,[]) ← (mir.interpret "caller" 1000 [.int .u8 (.pos n)]).toOption | none
  return outcome

open Rattle.Language in
private def report (x : Option Nat) : Option Machine.Outcome :=
  some
    (.returned
      (.aggregate (.instance_of 50 (to_args [.scalar (.int .u8)]))
        x.isSome.toNat (to_values (x.toList.map fun v => .int .u8 (.pos v)))))

#guard run 0 == report (some 42)
#guard run 1 == report (some 1)
#guard run 2 == report (some 2)
#guard run 3 == report none

private def one (t : TerminatorKind) : Body :=
  {caller with basicBlocks := #[bb t]}

private def calleeAt (e : Interface) (b : Body) (i : Nat) : Option Typed.Callee := do
  let f ← embed e b
  let (_,xs) ← readRows f
  let (_,arm) ← xs[i]?
  let (_,target,_) ← lastCall arm
  return target

private def external : Interface :=
  {env 0 with resolve := fun _ _ => some (.direct 100 ⟨[],[1]⟩)}

#guard calleeAt (env 0) caller 1 matches some (.function 1 ⟨[],[]⟩)
#guard calleeAt external caller 1 matches some (.function 131 ⟨[],[1]⟩)
#guard (embed external caller).bind graph == (embed (env 0) caller).bind graph
#guard
  match calleeAt external (one (.TailCall arg #[] ⟨0⟩)) 0 with
  | some (.indirect _) => true
  | _ => false

private def asmSite : InlineAsmTerminator :=
  ⟨
    .Asm,
    #[.String "test"],
    #[.InOut (.RegClass .X86_64 "reg") false arg (some ⟨0,#[]⟩),.Label 1],
    ⟨false,false,false,false,false,false,false,false,true⟩,
    #[],
    #[0,1],
    .Cleanup 2
  ⟩

#guard
  (embed (env 0)
    {
      caller with
        basicBlocks :=
          #[bb (.InlineAsm asmSite), bb .Return, bb .UnwindResume #[] true]
    }).bind
    graph
  == some
      [
        (0,[.switch,.arm [0],.jump 0,.arm [1],.jump 1,.otherwise,.jump 2]),
        (1,[.report]),(2,[.report])
      ]
#guard (embed (env 0) (one (.InlineAsm asmSite))).isNone
#guard (embed (env 0) (one (.FalseEdge 0 1))).isNone
#guard (embed (env 0) (one (.SwitchInt (.Copy ⟨1,#[.Index 2]⟩) ⟨#[],0⟩))).isNone
#guard (embed (env 0) (one .CoroutineDrop)).isNone
#guard (embed (env 0) (one (.Drop ⟨1,#[]⟩ 0 .Continue false (some 0)))).isNone
#guard (embedCrate #[⟨"bad",0,#[],one (.Goto 1 #[]),#[]⟩] env).isNone

end Tests.Rust.Embedding
