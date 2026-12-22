-- Local: AnTT comparison tooling for the Rust translation.
module

public import Rust.Translation.Emit.TypedBody

@[expose] public section
namespace Rust.Tools.AnTT

/-! Optional reference check. Print only the constructor subset produced by
    Rust.TypedBody.ofCrate. The helpers in tools/verify/Typed.antt supply the fixed fields.
    Never interpolate Rust source names or user strings into AnTT. -/

open Rattle.Typed

abbrev Output := Except String String

def list (xs : List String) : String :=
  if xs.isEmpty then "[]" else "[ " ++ String.intercalate ", " xs ++ " ]"

def numbers (xs : List Nat) := list (xs.map toString)

def args (a : Arguments) : Output := do
  unless a.lifetimes.isEmpty do
    throw "unexpected lifetimes"
  return s!"(arguments {numbers a.terms})"

def parameter : Parameter × Nat → Output
  | (.type_parameter name,i) =>
      if name == s!"T{i}" then
        .ok s!"T.type_parameter \"T{i}\""
      else
        .error "unexpected type name"
  | (.const_parameter name,i) =>
      if name == s!"N{i}" then
        .ok s!"T.const_parameter \"N{i}\""
      else
        .error "unexpected const name"
  | (.witness_parameter ⟨0,trait,[],[self],[]⟩,_) => .ok s!"witness {trait} {self}"
  | _ => .error "unsupported AnTT parameter"

def access : Access → Output
  | .shared => .ok "T.shared"
  | .unique => .ok "T.unique"
  | _ => .error "unsupported AnTT access"

def term (t : Term) : Output :=
  match t with
  | .scalar .non_null => .ok "T.scalar M.non_null"
  | .dyn [⟨0,trait,[],[],[]⟩] .inferred => .ok s!"dynamic {trait}"
  | .scalar .unit => .ok "T.scalar M.unit"
  | .scalar .bool => .ok "T.scalar M.bool"
  | .scalar .usize => .ok "T.scalar M.usize"
  | .scalar .isize => .ok "T.scalar M.isize"
  | .scalar (.float fmt) | .scalar (.maybe_nan fmt) =>
      let name := (reprStr fmt).replace "Rattle.Ieee.Format." "F."
      let kind := if t matches .scalar (.float _) then "float" else "maybe_nan"
      .ok s!"T.scalar (M.{kind} {name})"
  | .scalar (.int k) =>
      .ok ("T.scalar (M.int " ++ (reprStr k).replace "Rattle.Language.IntTy." "M." ++ ")")
  | .maybe_uninit t => .ok s!"T.maybe_uninit {t}"
  | .pointer m t => .ok s!"T.pointer {m} {t}"
  | .function_type n ps ret => .ok s!"T.function_type {n} {numbers ps} {ret}"
  | .number n => .ok s!"T.number {n}"
  | .array e n => .ok s!"T.array {e} {n}"
  | .reference .inferred mode t => do
      return s!"T.reference T.inferred {← access mode} {t}"
  | .part w i => .ok s!"T.part {w} {i}"
  | .impl id a => do return s!"T.impl {id} {← args a}"
  | .named id a => do return s!"T.named {id} {← args a}"
  | _ => .error "unsupported AnTT term"

def decl : Declaration → Output
  | ⟨⟨0,0,""⟩,t,true,false,.in_local⟩ => .ok s!"decl {t} B.in_local"
  | ⟨⟨0,0,""⟩,t,true,false,.on_stack⟩ => .ok s!"decl {t} B.on_stack"
  | _ => .error "unsupported AnTT declaration"

def place : Place → String
  | .variable x => s!"(B.variable {x})"
  | .deref p t => s!"(B.deref {place p} {t})"
  | .field p i t => s!"(B.field {place p} {i} {t})"
  | .payload p v i t => s!"(B.payload {place p} {v} {i} {t})"
  | .element p i t => s!"(B.element {place p} {i} {t})"

def operand : Operand → String
  | .move x => s!"(B.move {x})"
  | .copy x => s!"(B.copy {x})"
  | .constant ty bits => s!"(B.constant {ty} {bits})"

def callee : Callee → Output
  | .indirect i => .ok s!"B.indirect {i}"
  | .function id a => do return s!"B.function {id} {← args a}"
  | .dyn_method none trait i a => do return s!"B.dyn_method none {trait} {i} {← args a}"
  | .method w trait i a => do return s!"B.method {w} {trait} {i} {← args a}"
  | _ => .error "unsupported AnTT callee"

def rvalue : Rvalue → Output
  | .address p => .ok s!"B.address {place p}"
  | .to_table w [] => .ok s!"B.to_table {w} []"
  | .to_pointer c => do return s!"B.to_pointer ({← callee c})"
  | .operand a => .ok s!"B.operand {operand a}"
  | .read p => .ok s!"B.read {place p}"
  | .take p => .ok s!"B.take {place p}"
  | .borrow mode p => do return s!"B.borrow {← access mode} {place p}"
  | .reborrow p => .ok s!"B.reborrow {place p}"
  | .unary op a =>
      let name :=
        (((reprStr op).replace "Rattle.Language.UnaryOp." "M.").replace
          "Rattle.Language.Mode." "M.").replace
          "Rattle.Ieee.Rounding." "A."
      .ok s!"B.unary ({name}) {operand a}"
  | .binary op a b =>
      let name :=
        ((reprStr op).replace "Rattle.Language.BinaryOp." "M.").replace
          "Rattle.Language.Mode." "M."
      .ok s!"B.binary ({name}) {operand a} {operand b}"
  | .cast a => .ok s!"B.cast {operand a}"
  | .to_slice a n => .ok s!"B.to_slice {operand a} {n}"
  | .const_value i => .ok s!"B.const_value {i}"
  | .variant_of p => .ok s!"B.variant_of {place p}"
  | .borrow_static id => .ok s!"B.borrow_static {id}"
  | .thread_local id => .ok s!"B.thread_local {id}"
  | .repeat a n => .ok s!"B.repeat {operand a} {n}"
  | .construct tag fields => .ok s!"B.construct {tag} {list (fields.map operand)}"
  | _ => .error "unsupported AnTT rvalue"

mutual
  def statement : Statement → Output
    | .assign x rv => do return s!"B.assign {x} ({← rvalue rv})"
    | .call x target xs => do
        return s!"B.call {x} ({← callee target}) {list (xs.map operand)}"
    | .write p a => .ok s!"B.write {place p} {operand a}"
    | .drop p w => .ok s!"B.drop {place p} {w}"
    | .scope xs b => do return s!"B.scope {numbers xs} {← body b}"
    | .branch a yes no => do return s!"B.branch {operand a} {← body yes} {← body no}"
    | .switch p cases => do return s!"B.switch {place p} {← arms cases}"
    | .block b => do return s!"B.block {← body b}"
    | .loop b => do return s!"B.loop {← body b}"
    | .exit depth => .ok s!"B.exit {depth}"
    | .return a => .ok s!"B.return {operand a}"
    | .abort => .ok "B.abort"
    | .unreachable => .ok "B.unreachable"
    | _ => .error "unsupported AnTT statement"

  def body : Body → Output
    | .skip => .ok "B.skip"
    | .seq ⟨0,0,""⟩ st rest => do return s!"(B.seq site ({← statement st}) {← body rest})"
    | _ => .error "unexpected source location"

  def arms : Arms → Output
    | .arm keys b rest => do return s!"(B.arm {numbers keys} {← body b} {← arms rest})"
    | .otherwise b => do return s!"(B.otherwise {← body b})"
end

def function (f : Rattle.Typed.Function) : Output := do
  unless f.table.lifetimes.isEmpty
          && f.table.outlives.isEmpty
          && f.flagged.isEmpty
          && f.must_move.isEmpty do
    throw "unexpected fields in AnTT function"
  let params := list (← f.table.parameters.zipIdx.mapM parameter)
  let terms := list (← f.table.terms.mapM term)
  let vars := list (← f.variables.mapM decl)
  return s!"fn {params} {terms} {f.table.in_mir} {f.parameter_count} {f.result} {vars} {← body f.body}"

def emitModule (m : Rust.TypedBody.Module) : Output := do
  let mut out := ""
  let mut calls := #[]
  for f in m.functions, i in [:m.functions.length] do
    out := out ++ s!"\nabbrev pub input_{i} : B.Function\ninput_{i} = {← function f}\n"
    calls := calls.push s!"lower_function (lang {m.first}) input_{i}"
  return out
  ++ "\nabbrev pub observed : List (Option M.Function)\nobserved = "
  ++ list calls.toList
  ++ "\n"

end Rust.Tools.AnTT
