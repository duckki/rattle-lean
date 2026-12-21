-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Proof-side control stacks for sep/src/Adequate/{Thread,Plans}.antt.
module

public import Rattle.Logic.Sep.Adequate.Measure
public import Rattle.Logic.Sep.Adequate.Pool

@[expose] public section
namespace Rattle.Sep.Adequate
open Rattle.Assertions Rattle.Language Rattle.Machine Rattle.Denotation Rattle.Trees
  Rattle.Triples

variable {R : Resources.{0}} {L : Logic R} {p : Program} {me : Nat} {f : Fold}

-- A choice may finish immediately. A retry records the news offered on
-- the previous iteration. Partial loops and unmeasured calls can reset
-- the stack only when the thread shows that it owes nothing.
inductive Job : Type 1 where
  | choose {α : Type} (next : α → List Job)
  | wait (own : Patience) (body : News → List Job) (snapshot : News)
  | jump

abbrev Plan := List Job
def tick := Job.choose (fun _ : Unit => [])

-- Annotate the given derivation. The same call budget is used for each
-- operation of this frame. Sequencing leaves the continuation intact.
inductive Rated (L : Logic R) (c : Claim) (op : Job) : Line R → Line R → Plan → Prop where
  | ghost {I O} : (∀ s, Entails (I s) (ghostly L (O s))) → Rated L c op I O [tick]
  | step {I O} : (∀ s, Entails (I s) (tree_rule L c O s)) → Rated L c op I O [op]
  | seq {I O K a b} : Rated L c op I K a → Rated L c op K O b → Rated L c op I O (a ++ b)
  | cases {I O} {B : Type} {K : B → Line R} {a : B → Plan}
    : (∀ s, Entails (I s) (someA fun b => K b s)) → (∀ b, Rated L c op (K b) O (a b))
      → Rated L c op I O [.choose a]
  | wait {I O own top news} {body : News → Plan}
    : (∀ s, Entails (I s) (either (O s) (retry L c own top news s)))
      → (∀ latest,
          Rated L c op (top latest)
            (fun s => either (O s) (retry L c own top latest s)) (body latest))
      → Rated L c op I O [.wait own (fun n => op :: body n) news]
  | repeat {I O top a}
    : ¬ IsTotal c.fold
      → (∀ s, Entails (I s) (either (O s) (free L c.thread (tree_rule L c top s))))
      → Rated L c op top (fun s => either (O s) (free L c.thread (tree_rule L c top s))) a
      → Rated L c op I O [.jump]
  | done {O} : Rated L c op O O []

theorem rate {I O : Line R} {c : Claim} (op : Job) (d : Leads L c I O)
    : ∃ a, Rated L c op I O a := by
  induction d with
  | by_ghost h => exact ⟨_,.ghost h⟩
  | by_step h => exact ⟨_,.step h⟩
  | by_way_of _ _ ih jh =>
      obtain ⟨_,u⟩ := ih
      obtain ⟨_,v⟩ := jh
      exact ⟨_,.seq u v⟩
  | by_cases _ _ h _ ih =>
      obtain ⟨_,u⟩ := Classical.axiomOfChoice ih
      exact ⟨_,.cases h u⟩
  | by_waiting _ _ _ h _ ih =>
      obtain ⟨_,u⟩ := Classical.axiomOfChoice ih
      exact ⟨_,.wait (fun s v r x => ⟨false,h s v r x⟩) u⟩
  | by_repeating lax _ h _ ih =>
      obtain ⟨_,u⟩ := ih
      exact ⟨_,.repeat lax (fun s v r x => ⟨false,h s v r x⟩) u⟩

def Offers : Job → Plan → Prop
  | .choose next, a => a = [] ∨ ∃ i, next i = a
  | _,_ => False

-- A budget must cover the second half of a system call, and the body
-- and return of every permitted measured call. No bound on branching.
structure Row (L : Logic R) (f : Fold) where
  i : Invocation
  z : L.Ghost i
  call : CanCall f (L.fold i z)
  n : Measure
  size : (L.fold i z).measure = some n

inductive Budget (L : Logic R) (p : Program) (me : Nat) : Fold → Job → Prop where
  | mk {f op} {inner : Row L f → Job} {a : Row L f → Plan}
    : Offers op [] → Offers op [tick] → (∀ r, Budget L p me (L.fold r.i r.z) (inner r))
      → (∀ r,
          Rated L ⟨me,L.fold r.i r.z⟩ (inner r) (at_tree (enter p r.i) (L.pre me r.i r.z))
            (at_return (L.post me r.i r.z)) (a r))
      → (∀ r, Offers op (a r ++ [tick])) → Budget L p me f op

private theorem enclose (b : Bodies L p) (f : Fold)
    (inner : ∀ r : Row L f, ∃ op, Budget L p me (L.fold r.i r.z) op)
    : ∃ op, Budget L p me f op := by
  obtain ⟨op,ok⟩ := Classical.axiomOfChoice inner
  obtain ⟨a,h⟩ := Classical.axiomOfChoice fun r : Row L f =>
    rate (op r) (b.meets r.i me r.z).leads
  refine ⟨.choose (fun r : Option (Row L f) => (r.map a).getD [] ++ [tick]),
    .mk (.inl rfl) (.inr ⟨none,rfl⟩) ok h (fun r => .inr ⟨some r,rfl⟩)⟩

theorem budget (b : Bodies L p) (me : Nat) (f : Fold) : ∃ op, Budget L p me f op := by
  have measured (m : Measure) (g : Fold) (e : g.measure = some m)
      : ∃ op, Budget L p me g op := by
    induction m using measure_wf.induction generalizing g with
    | h m ih =>
        apply enclose b
        intro r
        exact ih _ (r.call.smaller e r.size) _ r.size
  exact enclose b f fun r => measured _ _ r.size

end Rattle.Sep.Adequate
