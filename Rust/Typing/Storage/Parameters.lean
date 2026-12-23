-- Local: Interpret structured Rust argument types as products of Rattle reference holders.
module

public import Rust.Typing.Storage.Origins

@[expose] public section
namespace Rust.Storage

open Rattle Rattle.Language Rattle.Assertions Rattle.Triples.State Rattle.Checker
open Rattle.Typing Rattle.Sep.Statements Rust.References Rust.Borrow.Flow Rust.Transfers

/-- A parameter can supply multiple roots. Each root names a reference
    component of a parameter, independently of its index in the bundle. -/
structure Parameters where
  args : RegisterTypes
  taken : List Local
  component : Local → Rust.Borrow.Flow.Slot
  sources : Sources

variable {C : Type} {D : Declarations} {S : Setting (space C)}

/-- Match the borrowed components to the source signature and check
    that spilling an argument preserves the facts used at dispatch. -/
structure Parameters.Matches (p : Parameters) (F : Frame D) (src : Source)
    (f : Language.Function)
    : Prop where
  distinct : p.taken.Nodup
  bound : ∀ i ∈ p.taken, i < f.parameters.length
  roots : p.args.roots.Nodup
  unique : (p.args.roots.map p.component).Nodup
  kind
    : ∀ r ∈ p.args.roots,
        (p.component r).1 ∈ p.taken ∧ src.kind (p.component r) = some (p.args.cap r)
  complete
    : ∀ i,
        i < f.parameters.length
        → ∀ path cap,
            src.kind (i,path) = some cap → (i,path) ∈ p.args.roots.map p.component
  spill : ∀ i ∈ p.taken, ∀ c, local_type F i = some c → Stores D c (p.sources i)
  plain : ∀ i, i ∉ p.taken → p.sources i = .value

/-- Open the same holders for every call. The values and ownership they
    supply select a case, such as the length and index of an input slice.
    Each case accounts for the entire bundle.
    The split has no access to the body or to its execution. -/
structure ParameterOwnership {I : Type} (Z : Scene D S) (s : Checker.State)
    (around : Around) (f : Language.Function) (taken : List Local)
    (params : I → Parameters) (Q : Local → Value → Pred C)
    (P : I → Local → Value → Pred C)
    : Prop where
  frame : FrameMatches Z s around f
  fixed : ∀ a, (params a).taken = taken
  holder : ∀ i ∈ taken, ReferenceTo Z s i (Q i)
  split
    : ∀ values,
        Entails (supplied Q values taken)
          (someA
            fun a =>
              someA
                fun base =>
                  given (∀ i ∈ taken, ((params a).sources i).Holds base (values i))
                    (bundle (P a) base (params a).args.roots))
  own
    : ∀ a,
        let args := (params a).args
        ∀ i ∈ args.roots, Footprint D (P a i) (args.cap i) (args.fields i)

structure ParameterFamily {I : Type} (Z : Scene D S) (s : Checker.State) (around : Around)
    (f : Language.Function) (taken : List Local) (params : I → Parameters)
    (Q : Local → Value → Pred C) (P : I → Local → Value → Pred C)
    : Prop
    extends ParameterOwnership Z s around f taken params Q P where
  result
    : ∀ a base w,
        HasType D Z.typing.frame.result w
        → Entails (bundle (P a) base (params a).args.roots ∗ Z.typing.carried)
            ((activation S Z.typing).post w)

/-- An input type with a single fixed interpretation. -/
abbrev ParameterInput (Z : Scene D S) (s : Checker.State) (around : Around)
    (f : Language.Function) (p : Parameters) (Q P : Local → Value → Pred C) :=
  ParameterFamily Z s around f p.taken (fun _ : Unit => p) Q (fun _ => P)

end Rust.Storage
