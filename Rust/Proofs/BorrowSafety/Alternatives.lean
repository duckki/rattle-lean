-- Local: All possible sources are checked, independently on each visit.
module

public import Rust.Logic.BorrowSafety.Analysis.Alternatives
public import Rust.Proofs.BorrowSafety.Routes

@[expose] public section
namespace Rust.Borrow.Flow

private theorem complete {α : Type} {rows : List (List α)}
    (total : ∀ xs ∈ rows, ∃ x, x ∈ xs)
    : ∃ row, row ∈ combinations rows := by
  induction rows with
  | nil => exact ⟨[],.head _⟩
  | cons xs rest ih =>
      obtain ⟨x,mem⟩ := total xs (.head _)
      obtain ⟨tail,inside⟩ := ih (fun ys h => total ys (.tail _ h))
      exact ⟨x :: tail,List.mem_flatMap.mpr ⟨x,mem,List.mem_map.mpr ⟨tail,inside,rfl⟩⟩⟩

private theorem covers {α : Type} {rows : List (List α)} {x : α}
    (total : ∀ xs ∈ rows, ∃ y, y ∈ xs) (item : ∃ xs ∈ rows, x ∈ xs)
    : ∃ row ∈ combinations rows, x ∈ row := by
  induction rows with
  | nil => simp at item
  | cons xs rest ih =>
      obtain ⟨ys,member,mem⟩ := item
      have all := fun zs h => total zs (List.mem_cons_of_mem xs h)
      rcases List.mem_cons.mp member with rfl|h
      · obtain ⟨tail,inside⟩ := complete all
        exact ⟨x :: tail,List.mem_flatMap.mpr ⟨x,mem,List.mem_map.mpr ⟨tail,inside,rfl⟩⟩,.head _⟩
      · obtain ⟨y,head⟩ := total xs (.head _)
        obtain ⟨tail,inside,found⟩ := ih all ⟨ys,h,mem⟩
        exact ⟨y :: tail,List.mem_flatMap.mpr ⟨y,head,List.mem_map.mpr ⟨tail,inside,rfl⟩⟩,.tail _ found⟩

private theorem candidates (r : Route)
    : ∀ xs ∈ (r.links.map Prod.snd).eraseDups.map r.candidates, ∃ x, x ∈ xs := by
  intro xs h
  obtain ⟨d,member,rfl⟩ := List.mem_map.mp h
  obtain ⟨pair,inList,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp member)
  exact ⟨pair,List.mem_filter.mpr ⟨inList,by simp⟩⟩

/-- Each source of a shared result occurs in at least one complete
    selection, with no changes to the operand accesses. -/
theorem origin_selection
    : ∀ (r : Route) s d,
        (s,d) ∈ r.links
        → ∃ chosen ∈ r.choices, (s,d) ∈ chosen.links ∧ chosen.events = r.events := by
  intro r s d member
  have hd : d ∈ (r.links.map Prod.snd).eraseDups :=
    List.mem_eraseDups.mpr (List.mem_map.mpr ⟨(s,d),member,rfl⟩)
  obtain ⟨row,inside,found⟩ := covers (x := (s,d)) (candidates r)
    ⟨_,List.mem_map.mpr ⟨d,hd,rfl⟩,List.mem_filter.mpr ⟨member,by simp⟩⟩
  exact ⟨_,List.mem_map.mpr ⟨row,inside,rfl⟩,found,rfl⟩

private theorem block_choice (rs : Transfers) (n : Nat) (r chosen : Route)
    (here : (n,r) ∈ rs) (member : chosen ∈ r.choices)
    : ∃ row ∈ choices rs, (n,chosen) ∈ row := by
  apply covers
  · intro xs h
    obtain ⟨⟨m,t⟩,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨row,inside⟩ := complete (candidates t)
    exact ⟨_,List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨row,inside,rfl⟩,rfl⟩⟩
  · exact ⟨_,List.mem_map.mpr ⟨(n,r),here,rfl⟩,List.mem_map.mpr ⟨chosen,member,rfl⟩⟩

/-- A successful graph justifies every declared joint outcome on every
    visit, with its own writes and result checked in the same environment. -/
theorem every_branch (src : Source) (count : Nat) (cases : Cases)
    (f : Rattle.Language.Function) (safe : Rust.BorrowSafe (src.branch count cases) f)
    {b prior} (lt : b < count)
    (path : Reaches ((src.branch count cases).accesses f) b prior) {rows row n chosen}
    (raw : cases b = some rows) (inside : row ∈ rows) (found : (n,chosen) ∈ row)
    : let graph := src.branch count cases
      ∃ xs next before,
        src.accesses f b = some (xs,next)
        ∧ before.flatMap Step.source = prior ++ xs.take n
        ∧ Follows graph f (Borrow.Flow.initial graph f) before
        ∧ CanRoute graph (before.foldl Borrow.Flow.update (Borrow.Flow.initial graph f))
            chosen := by
  intro graph
  obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp inside
  have bound := (List.getElem?_eq_some_iff.mp atIndex).choose
  have pos : 0 < count := Nat.zero_lt_of_lt lt
  have high : ¬ alternative count b i < count := by
    unfold alternative
    rw [Nat.mul_succ]
    omega
  have base : alternative count b i % count = b := by
    rw [alternative,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]
  have index : alternative count b i / count - 1 = i := by
    rw [alternative,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt lt]
    omega
  let edges := (List.range (rows).length).map (alternative count b)
  have entry : graph.accesses f b = some ([],edges) := by
    have nonempty : rows ≠ [] := fun h => by rw [h] at inside; contradiction
    simp [graph,Source.branch,branchRows,lt,raw,guard,nonempty,edges]
  have reached : Reaches (graph.accesses f) (alternative count b i) prior := by
    simpa using Reaches.edge path entry
      (show alternative count b i ∈ edges from List.mem_map.mpr ⟨i,List.mem_range.mpr bound,rfl⟩)
  have routes : graph.routes (alternative count b i) = some row := by
    simp [graph,Source.branch,high,base,index,raw,atIndex]
  obtain ⟨xs,next,before,get,history,flow,ok⟩ :=
    reachable_route _ _ safe _ _ reached row routes n chosen found
  simp only [Source.branch,branchRows,ite_eq_right high,base] at get
  obtain ⟨⟨es,js⟩,raw,get⟩ := Option.bind_eq_some_iff.mp get
  obtain ⟨_,_,same⟩ := Option.bind_eq_some_iff.mp get
  cases Option.some.inj same
  exact ⟨_,_,before,raw,history,flow,ok⟩

/-- Every possible origin must justify its constraints after precisely
    the preceding accesses, including on subsequent visits to a loop. -/
theorem all_selections
    : ∀ (src : Source) count f,
        let graph := src.distinguish count
        Rust.BorrowSafe graph f
        → ∀ b prior,
            b < count
            → Reaches (graph.accesses f) b prior
            → ∀ rs,
                src.routes b = some rs
                → ∀ n r,
                    (n,r) ∈ rs
                    → ∀ chosen ∈ r.choices,
                        ∃ xs next before,
                          src.accesses f b = some (xs,next)
                          ∧ before.flatMap Step.source = prior ++ xs.take n
                          ∧ Follows graph f (Borrow.Flow.initial graph f) before
                          ∧ CanRoute graph
                              (before.foldl Borrow.Flow.update
                                (Borrow.Flow.initial graph f))
                              chosen := by
  intro src count f graph safe b prior lt path rs raw n r present chosen member
  obtain ⟨row,inside,found⟩ := block_choice rs n r chosen present member
  exact every_branch src count src.selections f safe lt path
    (by simp [Source.selections,raw]) inside found

end Rust.Borrow.Flow

namespace Rust.Borrow.Flow
open Places

/-- Accesses to other locals cannot silently replace an input origin.
    Assume no new loan is issued and no loans are live initially. -/
theorem untouched_input
    : ∀ src f xs (s : Slot),
        Follows src f (Borrow.Flow.initial src f) xs
        → (∀ e ∈ xs.flatMap Step.source,
            e.2.action = .copy ∨ (e.1 ≠ s.1 ∧ (e.2.action = .move ∨ e.2.action = .write)))
        → let env := xs.foldl Borrow.Flow.update (Borrow.Flow.initial src f)
          env.lookup s = (Borrow.Flow.initial src f).lookup s ∧ env.absent s = false := by
  intro src f xs s
  generalize start : initial src f = env
  have empty : ∀ k, env.active k = none := by subst env; exact fun _ => rfl
  have present : env.absent s = false := by subst env; rfl
  clear start
  induction xs generalizing env with
  | nil => exact fun _ _ => ⟨rfl,present⟩
  | cons e es ih =>
      intro ok plain
      have rest := fun a h => plain a (List.mem_append_right e.source h)
      have preserve
          : (∀ k, (update env e).active k = none)
            ∧ (update env e).absent s = false
            ∧ (update env e).lookup s = env.lookup s := by
        cases e with
        | finish i k =>
            obtain ⟨_,_,bad,_⟩ := ok.valid
            rw [empty] at bad
            contradiction
        | borrowProduct a pre dest =>
            have bad := plain a.issue (List.mem_append_left _ (Step.product_issue a pre dest))
            cases m : a.mutable <;> simp [Loan.issue,m] at bad
        | borrow a | activate a | borrowParts a _ _ | borrowField a _ _ =>
            have bad := plain a.issue (.head _)
            cases h : a.mutable <;> simp [Loan.issue,h] at bad
        | deinit i _ | destroy i _ =>
            have bad := plain _ (.head _)
            simp at bad
        | reserve a =>
            have bad := plain _ (.head _)
            simp at bad
        | write i path =>
            have diff : i ≠ s.1 := ((plain _ (.head _)).resolve_left (by intro h; contradiction)).1
            have other : s ≠ (i,[]) := fun same => diff (congrArg Prod.fst same).symm
            exact ⟨empty,present,by simp [update,renew,beq_iff_eq,other]⟩
        | read i path move =>
            cases move
            · exact ⟨empty,present,rfl⟩
            have diff : i ≠ s.1 := ((plain _ (.head _)).resolve_left (by intro h; contradiction)).1
            have inactive : owners env i = [] := by
              unfold owners
              cases env.origins i <;> simp [empty]
            exact ⟨
              empty,
              by simp [update,destroyAt,Under,diff,inactive,present],
              by simp [update,destroyAt,Under,diff,inactive]
            ⟩
        | route r =>
            have away : ¬ r.underResult s := by
              intro hit
              have writes := r.writes_of_underResult hit
              have event : (r.dest.1,⟨r.dest.2,.write⟩) ∈ r.events := by
                simp [Route.events,writes]
              exact ((plain _ (List.mem_append_left _ event)).resolve_left (by intro h; contradiction)).1
                (r.under_of_underResult hit).1
            have miss : r.links.find? (fun pair => pair.2 == s) = none := by
              apply List.find?_eq_none.mpr
              rintro ⟨x,y⟩ h
              have sub := (ok.valid.2.2.2.2.1 x y h).2.1
              exact fun eq => away (eq_of_beq eq ▸ sub)
            have keep : r.inputs.any (fun a => a.move && decide (Under a.slot s)) = false := by
              simp only [List.any_eq_false, Bool.and_eq_true,decide_eq_true_eq]
              intro a h
              have access := plain a.event
                (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨a,h,rfl⟩)))
              cases m : a.move
              · simp
              simp [Input.event,readMode,m] at access
              simp [Under,access]
            have notRetired : retiredBy env r s.1 = false := by
              apply List.any_eq_false.mpr
              intro a _
              have inactive : owners env a.slot.1 = [] := by
                unfold owners
                cases env.origins a.slot.1 <;> simp [empty]
              simp [inactive]
            have same : (if r.writesResult then view env r.dest else id) s = s := by
              have inactive : owners env r.dest.1 = [] := by
                unfold owners
                cases env.origins r.dest.1 <;> simp [empty]
              cases r.writesResult <;> simp [view,inactive]
            exact ⟨
              transferActive.empty empty r,
              by
                simp only [update,writeThrough,changedOwner.inactive empty,refresh.unchanged,replacedKeys.inactive empty,Origin.rebind_empty,no_install_without_loan empty,same,route,miss,keep,notRetired,ite_eq_right away,present]; rfl,
              by
                simp only [update,writeThrough,changedOwner.inactive empty,refresh.unchanged,replacedKeys.inactive empty,Origin.rebind_empty,no_install_without_loan empty,same,route,miss,keep,notRetired,ite_eq_right away]
                simp
            ⟩
        | _ => exact ⟨empty,present,rfl⟩
      obtain ⟨look,still⟩ := ih _ preserve.1 preserve.2.1 ok.2 rest
      exact ⟨look.trans preserve.2.2,still⟩
end Rust.Borrow.Flow
