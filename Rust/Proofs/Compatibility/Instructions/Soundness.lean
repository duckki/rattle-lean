-- Local: structural typing derives triples for all Rattle statement and control forms.
module

public import Rust.Logic.Typing.Instructions.Body
public import Rust.Proofs.Compatibility.Instructions.Effects
public import Rust.Proofs.Compatibility.Control.Loops

@[expose] public section
namespace Rust.Instructions
open Rattle Rattle.Language Rattle.Denotation Rattle.Triples Rattle.Assertions
  Rattle.Trees
open Rust.Compatibility

variable {R : Resources.{0}} {A B : Type} {L : Logic R} {c : Claim}
  {S : Rule R A} {T : A → Rule R B} {t : Code A} {k : A → Code B}

def Justifies (L : Logic R) (c : Claim) (s : Rule R A) (code : Code A) :=
  ∀ {P Q}, s P Q → Triple L c P code Q

theorem result_sound (a : A) : Justifies L c (result a) (Trees.pure a) :=
  fun h => Triple.ret h

theorem require_sound (a : Option A) : Justifies L c (require a) (or_fault a) := by
  cases a with
  | some a => exact result_sound a
  | none => exact fun h => Effects.sound (.impossible h)

theorem effects_sound (t : Code A) : Justifies L c (effects L c t) t :=
  fun h => Effects.sound h

theorem Justifies.seq (start : Justifies L c S t) (next : ∀ a, Justifies L c (T a) (k a))
    : Justifies L c (Instructions.seq S T) (t >>= k) := by
  rintro P Q ⟨valid,out,first,more⟩
  exact Bind.bind_when (start first) (fun a h => next a (more a h))

theorem Justifies.reserve (needed : Bool) (room : Room) (run : Justifies L c S t)
    : Justifies L c S (reserving needed room t) := by
  intro P Q h
  cases needed
  · exact run h
  · exact Triple.reserve (next := fun _ => t) (room := room) (Bind.root_node _) (run h)

theorem repeat_sound {step : Locals → Rule R Flow} {run : Locals → Code Flow}
    (one : ∀ x, Justifies L c (step x) (run x)) (l : Locals)
    : Justifies L c (repeatBody L c step l)
        (iterate (fun x => run x >>= fun r => Trees.pure (after_iteration r)) l) := by
  rintro P Q ⟨mode,I,start,steps⟩
  apply Bind.consequence start _ (fun _ => entails_refl _)
  have back : ∀ x, Triple L c (I x)
      (run x >>= fun r => Trees.pure (after_iteration r))
      (Sum.elim (fun y => mode.again L x y (I y)) Q) :=
    fun x => Bind.bind_triple (one x (steps x)) (fun _ => Triple.ret (entails_refl _))
  cases mode with
  | partialClaim ok => exact Proofs.iterate_partial (I := I) ok back
  | decreasing lt wf => exact Proofs.iterate_wf (I := I) wf back

variable (L : Logic R) (c : Claim)

mutual
  theorem body_sound (ctx : Context) (types : List Ty) (b : Body) (l : Locals)
      : Justifies L c (body L c ctx types b l) (run_body ctx types b l) := by
    cases b with
    | skip => rw [body,run_body]; exact result_sound _
    | seq st tail =>
        rw [body,run_body]
        apply Justifies.seq (Justifies.reserve _ _ (statement_sound ctx types st l))
        intro r
        cases r with
        | normally l' => exact body_sound ctx types tail l'
        | exiting | returning => exact result_sound _

  theorem statement_sound (ctx : Context) (types : List Ty) (st : Statement) (l : Locals)
      : Justifies L c (statement L c ctx types st l) (run_statement ctx types st l) := by
    cases st with
    | assign | store | vector | bulk | call | read_constant =>
        rw [statement]
        exact effects_sound _
    | with_storage x ty b =>
        rw [statement,run_statement]
        apply Justifies.seq (effects_sound _)
        intro ptr
        apply Justifies.seq (require_sound _)
        intro inner
        apply Justifies.seq (body_sound ctx types b inner)
        exact fun r => Justifies.seq (effects_sound _) (fun _ => result_sound r)
    | with_witness table tr terms vars b =>
        rw [statement,run_statement]
        apply Justifies.seq (require_sound _)
        intro w
        apply Justifies.reserve
        dsimp only
        cases can_enter (with_terms ctx w terms) (types ++ vars) with
        | false => exact effects_sound _
        | true =>
            simp only [Bool.cond_true]
            apply Justifies.reserve
            apply Justifies.seq (body_sound _ _ b l)
            exact fun _ => Justifies.reserve _ _ (result_sound _)
    | cond a yes no =>
        rw [statement,run_statement]
        apply Justifies.seq (require_sound _)
        intro test
        cases test
        · exact body_sound ctx types no l
        · exact body_sound ctx types yes l
    | switch a cases =>
        rw [statement,run_statement]
        apply Justifies.seq (require_sound _)
        exact fun bits => arms_sound ctx types cases bits l
    | block b =>
        rw [statement,run_statement]
        exact Justifies.seq (body_sound ctx types b l) (fun r => result_sound (after_block r))
    | loop b =>
        rw [statement,run_statement]
        exact repeat_sound (body_sound ctx types b) l
    | exit | label => rw [statement,run_statement]; exact result_sound _
    | «return» => rw [statement,run_statement]; exact require_sound _
    | abort => rw [statement,run_statement]; exact effects_sound _
    | unreachable =>
        rw [statement,run_statement]
        exact fun h => Effects.sound (.impossible h)

  theorem arms_sound (ctx : Context) (types : List Ty) (cases : Arms) (bits : Nat)
      (l : Locals)
      : Justifies L c (arms L c ctx types cases bits l)
          (run_arms ctx types cases bits l) := by
    cases cases with
    | otherwise b => rw [arms,run_arms]; exact body_sound ctx types b l
    | arm keys b rest =>
        rw [arms,run_arms]
        cases is_some (Language.find (eqb bits) keys)
        · exact arms_sound ctx types rest bits l
        · exact body_sound ctx types b l
end

/-- A jump only changes the program counter. The postcondition checks the
    source edge and its progress obligation with the updated locals. -/
theorem jump {D : Declarations} {F : Sep.Statements.Frame D} {pc n : Nat}
    {l : Locals} {P : Assertion R} {Q : Flow → Assertion R}
    (slot : Sep.Statements.local_type F pc = some (.scalar (.int .u32)))
    (bound : n < 2 ^ 32)
    (post : Entails P (Q (.normally (Denotation.update l pc (.int .u32 (.pos n))))))
    : body L c (Sep.Statements.context_for F) F.locals
        (Transfers.toBlock pc n ⨾ .skip) l P Q := by
  rw [body]
  refine ⟨fun _ => True,Q,?_,?_⟩
  · unfold Transfers.toBlock
    rw [statement]
    apply Effects.returns (a := Flow.normally (Denotation.update l pc (.int .u32 (.pos n))))
    · exact (congrArg root (eq_pure (Proofs.run_toBlock (l := l) slot bound))).trans rfl
    · exact fun v r p => ⟨trivial,post v r p⟩
  · intro r _
    cases r <;> exact entails_refl _

theorem unreachable_iff (ctx : Context) (types : List Ty) (tail : Body) (l : Locals)
    (P : Assertion R) (Q : Flow → Assertion R)
    : body L c ctx types (.unreachable ⨾ tail) l P Q ↔ Entails P never := by
  rw [body,statement]
  constructor
  · rintro ⟨_,_,h,_⟩
    exact h
  · intro no
    exact ⟨fun _ => False,fun _ => never,no,fun _ h => False.elim h⟩

end Rust.Instructions
