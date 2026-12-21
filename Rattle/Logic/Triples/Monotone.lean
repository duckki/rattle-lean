-- Reference: rattle/logic/sep/src/Proofs/Weaken.antt
-- Reference: rattle/logic/triples/src/Leading.antt
module

public import Rattle.Logic.Assertions.Separation
public import Rattle.Logic.Triples.Triple

@[expose] public section
namespace Rattle.Triples
open Rattle.Assertions Rattle.Denotation Rattle.Machine Rattle.Language
variable {R : Resources.{0}} {L : Logic R} {P Q : Assertion R} {c : Claim}

theorem under_wand (X : Assertion R) (h : Entails P Q) : Entails (wand X P) (wand X Q) :=
  fun _ _ a w g s t j x => h w t (a w g s t j x)

theorem under_all {I : Sort _} {F G : I → Assertion R} (h : ∀ i, Entails (F i) (G i))
    : Entails (allA F) (allA G) :=
  fun v r a i => h i v r (a i)

theorem under_at (v : View) (h : Entails P Q) : Entails (at_view P v) (at_view Q v) :=
  fun _ => h v

theorem under_upd (h : Entails P Q) : Entails (upd P) (upd Q) :=
  upd_then (entails_refl _) (preserve h)

theorem under_shift (h : Entails P Q) : Entails (shift L P) (shift L Q) :=
  under_all
    fun _ => under_all fun _ => under_wand _ (under_upd (frame (entails_refl _) h))

theorem under_free (me : Nat) (h : Entails P Q) : Entails (free L me P) (free L me Q) :=
  frame (entails_refl _) (under_wand _ h)

theorem under_view {F G : World → Nat → Assertion R} {me : Nat}
    (h : ∀ w n, Entails (F w n) (G w n))
    : Entails (from_view L me F) (from_view L me G) := by
  rintro _ _ ⟨v,x,y,j,f,g⟩
  exact ⟨v,x,y,j,fun w n k => under_wand _ (under_upd (h w n)) _ _ (f w n k),g⟩

theorem under_performs (r : Request) {F G : RequestAnswer r → Assertion R}
    (h : ∀ a, Entails (F a) (G a))
    : Entails (performs L c r F) (performs L c r G) := by
  have after (a) : Entails (afterwards L c r (F a)) (afterwards L c r (G a)) := by
    unfold afterwards
    split
    · apply under_all
      intro side
      cases side with
      | none =>
          exact under_all fun _ => under_all fun _ => under_wand _ (under_upd (frame (entails_refl _) (h a)))
      | some => exact entails_refl _
    · exact h a
  have act : Entails (acts L c r fun a => afterwards L c r (F a))
      (acts L c r fun a => afterwards L c r (G a)) := by
    rintro v x ⟨i,y,z,j,seen,replies⟩
    refine ⟨i,y,z,j,seen,under_view ?_ v z replies⟩
    rintro w n _ _ ⟨ok,k⟩
    exact ⟨ok,fun a recent enough => under_upd (frame (entails_refl _)
      (under_at _ (after a.answer))) _ _ (k a recent enough)⟩
  unfold performs beforehand
  split
  · apply under_all
    intro side
    cases side with
    | none => exact act
    | some => exact entails_refl _
  · exact act

theorem under_operation (o : Operation) {F G : Answer o → Assertion R}
    (h : ∀ a, Entails (F a) (G a))
    : Entails (once_allowed L c o F) (once_allowed L c o G) := by
  cases o with
  | inr i =>
      rintro v r ⟨z,can,meets⟩
      have row : Entails (meets_row L c.thread i z F) (meets_row L c.thread i z G) :=
        frame (entails_refl _) (under_all fun a => under_wand _ (h a))
      refine ⟨z,can,?_⟩
      cases e : (L.fold i z).measure <;> rw [e] at meets
      · exact under_free _ row v r meets
      · exact row v r meets
  | inl b =>
      cases b with
      | reserve => exact h ()
      | abort => exact entails_refl _
      | spawn i _ =>
          apply under_all
          intro child
          cases child with
          | none => exact h false
          | some => exact under_wand _ (under_shift (frame (entails_refl _) (h true)))
      | on_world r => exact under_performs r h
      | system_call name args =>
          apply under_all
          intro _
          apply under_view
          rintro _ _ _ _ ⟨ok,k⟩
          refine ⟨ok,fun z => under_upd (frame (entails_refl _) ?_) _ _ (k z)⟩
          intro _ r
          unfold at_view
          dsimp only
          unfold after_request
          split
          · exact id
          · exact under_performs (L := L) (c := c) (.await_reply z.call) h _ r

end Rattle.Triples
