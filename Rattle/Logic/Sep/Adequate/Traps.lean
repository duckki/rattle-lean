-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- From sep/src/Adequate/Traps.antt. A trap is a nonempty set of
-- configurations closed under all permitted physical and ghost steps.
module

public import Rattle.Logic.Sep.Adequate.Plans

@[expose] public section
namespace Rattle.Sep.Adequate
open Rattle.Assertions Rattle.Language Rattle.Machine Rattle.Denotation Rattle.Trees
  Rattle.Triples

variable {R : Resources.{0}} {L : Logic R} {p : Program} {me : Nat} {f : Fold}

universe u

structure Trap {X : Type u} (step : X → X → Prop) where
  has : X → Prop
  some : ∃ x, has x
  closed : ∀ {x y}, step x y → has x → has y

variable {X : Type u} {step : X → X → Prop} {T U : Trap step}

def Inner (T U : Trap step) := ∀ ⦃x⦄, U.has x → T.has x

def Trap.narrow (T : Trap step) (P : X → Prop)
    (h : ∃ x, T.has x ∧ P x)
    (keep : ∀ {x y}, step x y → T.has x → P x → P y)
    : Trap step where
  has x := T.has x ∧ P x
  some := h
  closed s a := ⟨T.closed s a.1,keep s a.1 a.2⟩

inductive Move (news : News) (can : Patience → News → Prop) (lax : Prop)
    : Plan → Plan → Prop where
  | pick {a b rest} : Offers a b → Move news can lax (a :: rest) (b ++ rest)
  | leave {own body old rest} : Move news can lax (.wait own body old :: rest) rest
  | again {own body old rest}
    : can own old
      → Move news can lax (.wait own body old :: rest)
          (body news ++ .wait own body news :: rest)
  | finish {rest} : Move news can lax (.jump :: rest) rest
  | jump {a b} : lax → Move news can lax a b

structure Pressure (T : Trap step) where
  atPlan : X → Plan → Prop
  present : ∀ {x}, T.has x → ∃ a, atPlan x a
  news : X → News
  can : X → Patience → News → Prop
  follows
    : ∀ {x y a},
        step x y
        → T.has x
        → atPlan x a
        → atPlan y a ∨ ∃ b, Move (news x) (can x) False a b ∧ atPlan y b
  moves
    : ∀ U,
        Inner T U
        → ∀ a,
            (∀ ⦃x⦄, U.has x → atPlan x a)
            → ∃ x y b, U.has x ∧ step x y ∧ Move (news x) (can x) False a b ∧ atPlan y b
  settles
    : ∀ own U,
        Inner T U → ∃ V, Inner U V ∧ ∀ ⦃x y⦄, V.has x → V.has y → ¬ can y own (news x)

namespace Pressure

variable (d : Pressure T)

def Avoid (U : Trap step) (a : Plan) := ∀ ⦃x⦄, U.has x → ¬ d.atPlan x a

def Next (U : Trap step) (a b : Plan) :=
  ∃ x, U.has x ∧ Move (d.news x) (d.can x) False a b

theorem before {a : Plan} (sub : Inner T U) (h : ∀ b, d.Next U a b → d.Avoid U b)
    : d.Avoid U a := by
  intro x hx ha
  let V := U.narrow (fun y => d.atPlan y a) ⟨x,hx,ha⟩ (by
    intro y z s hy here
    rcases d.follows s (sub hy) here with next | ⟨b,move,later⟩
    · exact next
    · exact False.elim (h b ⟨y,hy,move⟩ (U.closed s hy) later))
  obtain ⟨y,z,b,hy,s,m,next⟩ := d.moves V (fun _ v => sub v.1) a (fun _ v => v.2)
  exact h b ⟨y,hy.1,m⟩ (U.closed s hy.1) next

-- Every intermediate stack in the region must pass the exit, even
-- after restricting the run to a smaller trap.
structure Stretch (a out : Plan) where
  has : Plan → Prop
  start : has a
  closed : ∀ {b c}, has b → b ≠ out → d.Next T b c → has c ∨ c = out
  passes : ∀ U, Inner T U → d.Avoid U out → ∀ {b}, has b → d.Avoid U b

variable {d : Pressure T} {a b c : Plan}

def Stretch.id (d : Pressure T) (a : Plan) : d.Stretch a a where
  has p := p = a
  start := rfl
  closed := by
    intro p q e ne _
    exact False.elim (ne e)
  passes := by rintro _ _ h _ rfl; exact h

def Stretch.then (s : d.Stretch a b) (t : d.Stretch b c) : d.Stretch a c where
  has p := s.has p ∨ t.has p
  start := .inl s.start
  closed := by
    intro p q h ne step
    have k (h : t.has p) : (s.has q ∨ t.has q) ∨ q = c := (t.closed h ne step).imp Or.inr (fun x => x)
    rcases h with h|h
    · by_cases e : p = b
      · exact k (e.symm ▸ t.start)
      rcases s.closed h e step with l|rfl
      · exact .inl (.inl l)
      · exact .inl (.inr t.start)
    · exact k h
  passes := by
    intro U sub last p h
    have g : ∀ {q}, t.has q → d.Avoid U q := t.passes U sub last
    exact h.elim (s.passes U sub (g t.start)) g

def branching (d : Pressure T) {a out : Plan} (each : ∀ b, d.Next T a b → d.Stretch b out)
    : d.Stretch a out where
  has p := p = a ∨ ∃ b s, (each b s).has p
  start := .inl rfl
  closed := by
    rintro p q (rfl | ⟨b,s,h⟩) ne m
    · exact .inl (.inr ⟨q,m,(each q m).start⟩)
    · exact ((each b s).closed h ne m).imp (fun h => .inr ⟨b,s,h⟩) id
  passes := by
    intro U sub last p h
    rcases h with rfl|⟨b,s,h⟩
    · apply d.before sub
      rintro q ⟨x,hx,m⟩
      let k := each q ⟨x,sub hx,m⟩
      exact k.passes U sub last k.start
    · exact (each b s).passes U sub last h

theorem wait_move {own body old rest p} (h : d.Next U (.wait own body old :: rest) p)
    : p = rest
      ∨ ∃ x,
          U.has x
          ∧ d.can x own old
          ∧ p = body (d.news x) ++ .wait own body (d.news x) :: rest := by
  obtain ⟨x,hx,m⟩ := h
  cases m with
  | pick h => contradiction
  | jump h => contradiction
  | leave => exact .inl rfl
  | again h => exact .inr ⟨x,hx,h,rfl⟩

def looping (d : Pressure T) (own : Patience) (body : News → Plan) (rest : Plan)
    (round
      : ∀ n, d.Stretch (body n ++ .wait own body n :: rest) (.wait own body n :: rest))
    (old : News)
    : d.Stretch (.wait own body old :: rest) rest := by
  let bottom := fun n => Job.wait own body n :: rest
  let region : Plan → Prop := fun p => ∃ n, p = bottom n ∨ (round n).has p
  have closed {p q} (h : region p) (s : d.Next T p q) : region q ∨ q = rest := by
    obtain ⟨n,r⟩ := h
    by_cases e : p = bottom n
    · subst p
      rcases wait_move s with e | ⟨x,_,_,rfl⟩
      · exact .inr e
      · exact .inl ⟨_,.inr (round (d.news x)).start⟩
    exact .inl ⟨n,((round n).closed (r.resolve_left e) e s).symm⟩
  refine ⟨region,⟨old,.inl rfl⟩,fun h _ s => closed h s,?_⟩
  intro U sub last p hp x hx here
  let loop := U.narrow (fun x => ∃ a, region a ∧ d.atPlan x a) ⟨x,hx,p,hp,here⟩ (by
    rintro y z step hy ⟨a,ha,g⟩
    rcases d.follows step (sub hy) g with r | ⟨b,m,hb⟩
    · exact ⟨a,ha,r⟩
    rcases closed ha ⟨_,sub hy,m⟩ with i | rfl
    · exact ⟨b,i,hb⟩
    exact False.elim (last (U.closed step hy) hb))
  obtain ⟨V,inner,no⟩ := d.settles own loop (fun _ h => sub h.1)
  have inT : Inner T V := fun _ h => sub (inner h).1
  have out : d.Avoid V rest := fun _ h => last (inner h).1
  have once (y) (hy : V.has y) : d.Avoid V (bottom (d.news y)) := by
    apply d.before inT
    intro q m
    rcases wait_move m with rfl | ⟨z,hz,can,_⟩
    · exact out
    · exact False.elim (no hy hz can)
  have stop (n) : d.Avoid V (bottom n) := by
    apply d.before inT
    intro q m
    rcases wait_move m with rfl | ⟨y,hy,_,rfl⟩
    · exact out
    · exact (round _).passes V inT (once y hy) (round _).start
  obtain ⟨y,hy⟩ := V.some
  obtain ⟨q,⟨n,h⟩,g⟩ := (inner hy).2
  rcases h with rfl|h
  · exact stop n hy g
  · exact (round n).passes V inT (stop n) h hy g

theorem pops (d : Pressure T) (j : Job) (rest : Plan)
    : Nonempty (d.Stretch (j :: rest) rest) := by
  apply Job.rec (motive_1 := fun j => ∀ r, Nonempty (d.Stretch (j :: r) r))
    (motive_2 := fun a => ∀ r, Nonempty (d.Stretch (a ++ r) r))
    _ _ _ _ _ j rest
  · intro α next ih r
    refine ⟨d.branching fun p h => Classical.choice ?_⟩
    obtain ⟨_,_,m⟩ := h
    cases m with
    | jump h => contradiction
    | pick h =>
        rcases h with e | ⟨i,e⟩
        · rw [e,List.nil_append]; exact ⟨.id d r⟩
        · rw [← e]; exact ih i r
  · intro own body snap ih r
    exact ⟨d.looping own body r (fun n => Classical.choice (ih n _)) snap⟩
  · intro r
    refine ⟨d.branching fun p h => Classical.choice ?_⟩
    obtain ⟨_,_,m⟩ := h
    cases m <;> first | contradiction | exact ⟨.id d r⟩
  · exact fun r => ⟨.id d r⟩
  · intro j a hj ha r
    exact ⟨(Classical.choice (hj (a ++ r))).then (Classical.choice (ha r))⟩

theorem impossible (d : Pressure T) : False := by
  have none (a : Plan) : d.Avoid T a := by
    induction a with
    | nil =>
        apply d.before (fun _ h => h)
        rintro b ⟨x,_,h⟩
        cases h <;> contradiction
    | cons j r ih =>
        obtain ⟨s⟩ := d.pops j r
        exact s.passes T (fun _ h => h) ih s.start
  obtain ⟨x,h⟩ := T.some
  obtain ⟨a,g⟩ := d.present h
  exact none a h g

end Pressure
end Rattle.Sep.Adequate
