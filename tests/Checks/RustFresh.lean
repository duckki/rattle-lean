-- Local: Rust 1.100.1 returns a new exclusive allocation without an input lifetime.
import Rust.Proofs.Coverage.Rebinding

namespace Tests.Rust.Fresh
open Rust.Borrow Rust.Borrow.Flow Rust.Borrow.Places Rust.Coverage
open Rust.Translation Miri.MIR

private def block (t : TerminatorKind) : BasicBlock :=
  ⟨#[],⟨⟨⟨0⟩,0⟩,t⟩,false⟩

private def call (ty : Nat) (arg : Operand) (dst next : Nat) : BasicBlock :=
  block
    (.Call (.Constant ⟨⟨0⟩,none,.Val .ZeroSized ty⟩) #[⟨⟨0⟩,arg⟩] ⟨dst,#[]⟩
      (some next) .Continue .Normal ⟨0⟩)

def leak (arg : Operand) : Rust.MIR.Function :=
  ⟨
    "leak",
    0,
    #[.int .u8,.ref .Mut 0,.boxed 0,.fnDef (.boxNew 0),.fnDef (.storage "leak" 0)],
    ⟨
      .Runtime .Optimized,
      0,
      none,
      #[1,2],
      #[
        call 3 (.Constant ⟨⟨0⟩,none,.Val (.Scalar (.Int 0 1)) 0⟩) 1 1,
        call 4 arg 0 2,
        block .Return
      ]
    ⟩,
    #[]
  ⟩

def crate := #[leak (.Move ⟨1,#[]⟩)]

def facts (_ : Nat) : BorrowEvidence where
  permissions _ _ := ⟨False,False⟩
  outlives _ := False
  info := {regions := {region := fun _ => some 0}}

private def src := (facts 0).source crate 0
private def fn := {(linkedFunction crate 0).get (by decide +kernel) with parameters := []}

private def transfer : Route :=
  ⟨[⟨(1,[]),true⟩],(0,[]),[],[],[],[((0,[]),.fresh)]⟩

-- A copied input cannot supply the ownership consumed by Box::leak.
#guard (routesAt (leak (.Copy ⟨1,#[]⟩)) {} 1).isNone

private def graph : Graph Step
  | 0 => some ([.write 1 []],[1])
  | 1 => some ([.route transfer],[2])
  | 2 => some ([.giveBack 0],[])
  | _ => none

private theorem matched : Matches src fn graph := by
  refine ⟨fun b => b = 0 ∨ b = 1 ∨ b = 2,.inl rfl,?_⟩
  rintro _ (rfl|rfl|rfl)
  all_goals
    refine ⟨_,_,rfl,by decide +kernel,by simp,?_,by simp,by decide +kernel,?_⟩
    · intro i u mem
      simp [Step.events,transfer,Route.events,Input.event] at mem
      repeat' (apply Or.elim mem <;> clear mem <;> intro mem)
      all_goals obtain ⟨rfl,_⟩ := mem; decide +kernel
    · first | intro _ _; rfl | simp

private theorem follows
    : Follows src fn (Flow.initial src fn) [.write 1 [],.route transfer,.giveBack 0] := by
  refine ⟨⟨rfl,trivial⟩,?_,⟨rfl,?_⟩,trivial⟩
  · refine ⟨?_,.inl (by decide),.inl (by decide),?_,by simp [transfer],?_,by simp [transfer]⟩
    · intro a h
      obtain rfl := List.mem_singleton.mp h
      exact ⟨rfl,trivial⟩
    · intro item h
      change item ∈ [((0,[]),true)] at h
      obtain rfl := List.mem_singleton.mp h
      exact rfl
    · intro dst h
      obtain rfl := List.mem_singleton.mp h
      exact ⟨by decide,rfl,by decide,by decide,by intro h; contradiction,by decide⟩
  · intro p m kind
    cases p with
    | cons => contradiction
    | nil =>
        exact ⟨⟨some .fresh,[],true⟩,.fresh,rfl,⟨rfl,by simp⟩,rfl,trivial,trivial,trivial⟩

theorem covered : LinkedCrateCoverage crate facts := by
  refine ⟨by decide +kernel,?_⟩
  intro i hi
  change i < 1 at hi
  obtain rfl : i = 0 := by omega
  refine ⟨fn,by decide +kernel,graph,linear_checks matched follows ?_ ?_⟩
  · intro j _
    match j with
    | 0 | 1 => exact ⟨⟨trivial,fun _ => List.not_mem_nil⟩,initial_allowed _,trivial⟩
    | _ + 2 => trivial
  · intro xs path
    cases path with
    | stop row sub => cases row; exact sub.trans ⟨_,rfl⟩
    | edge row step rest =>
        cases row
        obtain rfl := List.mem_singleton.mp step
        apply (List.prefix_append_right_inj _).mpr
        cases rest with
        | stop row sub => cases row; exact sub.trans ⟨_,rfl⟩
        | edge row step rest =>
            cases row
            obtain rfl := List.mem_singleton.mp step
            apply (List.prefix_append_right_inj _).mpr
            cases rest with
            | stop row sub => cases row; exact sub
            | edge row step => cases row; contradiction

end Tests.Rust.Fresh
