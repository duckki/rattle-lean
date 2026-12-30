-- Local: structural typing conditions for Rattle bodies produced by Rust lowering.
module

public import Rust.Logic.Typing.Instructions.Effects
public import Rattle.Logic.Semantics.Denotation.Denotation

@[expose] public section
namespace Rust.Compatibility
open Rattle Rattle.Triples Rattle.Denotation Rattle.Assertions Rattle.Language

-- Rattle's two ways to justify a loop. Keep the obligation ledger on a
-- partial back edge, or exhibit a strict decrease for every iteration.
inductive Progress (claim : Claim) where
  | partialClaim (ok : ¬ IsTotal claim.fold)
  | decreasing (lt : Locals → Locals → Prop) (wf : WellFounded lt)

variable {R : Resources.{0}} {claim : Claim}

def Progress.again (L : Logic R)
    : Progress claim → Locals → Locals → Assertion R → Assertion R
  | .partialClaim _, _, _, P => free L claim.thread P
  | .decreasing lt _, l, l', P => given (lt l' l) P

end Rust.Compatibility

namespace Rust.Instructions
open Rattle Rattle.Language Rattle.Denotation Rattle.Triples Rattle.Assertions
open Rust.Compatibility
variable {R : Resources.{0}} {A B : Type}

abbrev Rule (R : Resources.{0}) (A : Type) :=
  Assertion R → (A → Assertion R) → Prop

def result (a : A) : Rule R A := fun P Q => Entails P (Q a)

def require : Option A → Rule R A
  | some a => result a
  | none => fun P _ => Entails P never

/-- The continuation only needs a derivation for outcomes the first rule permits. -/
def seq (start : Rule R A) (next : A → Rule R B) : Rule R B :=
  fun P Q =>
    ∃ (possible : A → Prop) (out : A → Assertion R),
      start P (fun a => given (possible a) (out a)) ∧ ∀ a, possible a → next a (out a) Q

variable (L : Logic R) (c : Claim)

def effects (t : Code A) : Rule R A := fun P Q => Effects L c P t Q

def repeatBody (step : Locals → Rule R Flow) (l : Locals) : Rule R Flow :=
  fun P Q =>
    ∃ (mode : Progress c) (I : Locals → Assertion R),
      Entails P (I l)
      ∧ ∀ x,
          step x (I x)
            (fun r => Sum.elim (fun y => mode.again L x y (I y)) Q (after_iteration r))

-- Only individual instructions use the effect rules. Scopes and control flow
-- descend into their subterms, including late methods and witness scopes.
mutual
  def body (ctx : Context) (types : List Ty) : Body → Locals → Rule R Flow
    | .skip, l => result (.normally l)
    | .seq st tail, l =>
        seq (statement ctx types st l)
          fun
          | .normally l' => body ctx types tail l'
          | r => result r

  def statement (ctx : Context) (types : List Ty) : Statement → Locals → Rule R Flow
    | .assign x v, l => effects L c (run_statement ctx types (.assign x v) l)
    | .store p a, l => effects L c (run_statement ctx types (.store p a) l)
    | .vector x op, l => effects L c (run_statement ctx types (.vector x op) l)
    | .bulk x op args, l => effects L c (run_statement ctx types (.bulk x op args) l)
    | .call x name args, l => effects L c (run_statement ctx types (.call x name args) l)
    | .read_constant x src tr i, l =>
        effects L c (run_statement ctx types (.read_constant x src tr i) l)
    | .with_storage x ty b, l =>
        seq (effects L c (run_action (begin_storage ctx ty)))
          fun ptr =>
            seq (require (write ctx types l x ptr))
              fun inner =>
                seq (body ctx types b inner)
                  fun r =>
                    seq (effects L c (run_action (end_storage ctx ty ptr)))
                      fun _ => result r
    | .with_witness table tr terms vars b, l =>
        seq
          (require
            (Language.bind (Language.bind (read ctx l table) as_witness)
              (of_trait ctx.declarations tr)))
          fun w =>
            let inner := with_terms ctx w terms
            cond (can_enter inner (types ++ vars))
              (seq (body inner (types ++ vars) b l)
                fun r => result (after_scope types.length r))
              (effects L c (aborting .type_overflow))
    | .cond a yes no, l =>
        seq (require (Language.bind (read ctx l a) as_bool))
          fun test =>
            cond test (body ctx types yes l) (body ctx types no l)
    | .switch a cases, l =>
        seq (require (Language.bind (read ctx l a) as_bits))
          fun bits =>
            arms ctx types cases bits l
    | .block b, l => seq (body ctx types b l) fun r => result (after_block r)
    | .loop b, l => repeatBody L c (body ctx types b) l
    | .exit depth, l => result (.exiting depth l)
    | .return a, l => require (Language.bind (read ctx l a) fun v => some (.returning v))
    | .label _, l => result (.normally l)
    | .abort kind, _ => effects L c (aborting kind)
    | .unreachable, _ => fun P _ => Entails P never

  def arms (ctx : Context) (types : List Ty) : Arms → Nat → Locals → Rule R Flow
    | .arm keys b rest, bits, l =>
        cond (is_some (Language.find (eqb bits) keys)) (body ctx types b l)
          (arms ctx types rest bits l)
    | .otherwise b, _, l => body ctx types b l
end

end Rust.Instructions
