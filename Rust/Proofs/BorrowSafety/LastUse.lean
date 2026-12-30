-- Local: Lean proofs for the Rust adaptation of Rattle.
module

public import Rust.Logic.BorrowSafety.LastUse

@[expose] public section
namespace Rust.Borrow.Places

private theorem split_last (a : Loan) (tail : List Event)
    : ∃ live rest,
        tail = live ++ rest
        ∧ endAfterLast a tail = live ++ a.finish :: rest
        ∧ (live = [] ∨ ∃ pre e, live = pre ++ [e] ∧ e.1 = a.child)
        ∧ ∀ e ∈ rest, e.1 ≠ a.child := by
  induction tail with
  | nil => exact ⟨[],[],rfl,rfl,.inl rfl,by simp⟩
  | cons x xs ih =>
      rw [endAfterLast]
      split
      next used =>
        obtain ⟨live,rest,eq,out,last,dead⟩ := ih
        refine ⟨x :: live,rest,by rw [eq];rfl,by rw [out];rfl,.inr ?_,dead⟩
        rcases last with rfl | ⟨pre,e,rfl,child⟩
        · obtain ⟨e,mem,yes⟩ := List.any_eq_true.mp used
          rcases List.mem_cons.mp mem with rfl | old
          · exact ⟨[],e,rfl,eq_of_beq yes⟩
          · exact False.elim (dead e (by simpa [eq] using old) (eq_of_beq yes))
        · exact ⟨x :: pre,e,rfl,child⟩
      next unused =>
        refine ⟨[],x :: xs,rfl,rfl,.inl rfl,?_⟩
        intro e mem eq
        exact unused (List.any_eq_true.mpr ⟨e,mem,by simp [eq]⟩)

theorem last_use
    : ∀ a tail annotated,
        loanTrace a tail = some annotated → DirectEnd a tail annotated := by
  intro a tail annotated ok
  unfold loanTrace at ok
  split at ok
  next guard =>
    obtain rfl := Option.some.inj ok
    obtain ⟨live,rest,eq,out,last,dead⟩ := split_last a tail
    simp only [Bool.and_eq_true,bne_iff_ne,List.all_eq_true] at guard
    exact ⟨Ne.symm guard.1,guard.2,live,rest,eq,by rw [out],last,dead⟩
  contradiction

private theorem parsed {x y : Event} {a : Loan} (eq : readLoan x y = some a)
    : x = a.issue ∧ y = a.bindChild := by
  obtain ⟨i,path,action⟩ := x
  obtain ⟨j,dest,target⟩ := y
  cases action <;> cases dest <;> cases target <;>
    simp only [readLoan] at eq <;> cases eq <;> exact ⟨rfl,rfl⟩

private theorem original_issue (a : Loan) : original a.issue = true := by
  unfold Loan.issue
  cases a.mutable <;> rfl

private theorem placed {a : Loan} {tail out : List Event} (h : NestedEnds a tail out)
    : a.finish ∈ out ∧ out.filter original = a.issue :: a.bindChild :: tail := by
  induction h with
  | @direct a tail out step =>
      obtain ⟨_,uses,live,later,rfl,rfl,_,_⟩ := step
      have kept : (live ++ later).filter original = live ++ later := by
        apply List.filter_eq_self.mpr
        intro e mem
        specialize uses e mem
        unfold original
        cases he : e.2.action <;> try rfl
        all_goals simp [directUse,he] at uses
      rw [List.filter_append] at kept
      exact ⟨
        by simp,
        by simp [original_issue,show original a.bindChild = true from rfl,
          show original a.finish = false from rfl,kept]
      ⟩
  | @nested a b rest inner live later _ _ eq _ _ _ ih =>
      have kept := ih.2
      rw [eq,List.filter_append] at kept
      exact ⟨
        by simp,
        by simp [original_issue,show original a.bindChild = true from rfl,
          show original a.finish = false from rfl,kept]
      ⟩

private theorem ends {a : Loan} {tail out : List Event}
    (ok : chainTrace a tail = some out)
    : NestedEnds a tail out := by
  match tail with
  | [] | [_] => exact .direct (last_use _ _ _ ok)
  | x :: y :: rest =>
      rw [chainTrace] at ok
      cases eq : readLoan x y with
      | none => rw [eq] at ok; exact .direct (last_use _ _ _ ok)
      | some b =>
          rw [eq] at ok
          by_cases link : follows a b rest = true
          · simp only [link,↓reduceIte,Option.map_eq_some_iff] at ok
            obtain ⟨inner,child,rfl⟩ := ok
            have ih := ends child
            obtain ⟨live,later,split,annotated,last,dead⟩ := split_last a inner
            have owner : b.owner = a.child := by
              simp only [follows,Bool.and_eq_true,beq_iff_eq] at link
              exact link.1.1.1.1.2
            have inside : b.finish ∈ live := by
              have present := (placed ih).1
              rw [split,List.mem_append] at present
              exact present.resolve_right fun mem => dead _ mem owner
            obtain ⟨rfl,rfl⟩ := parsed eq
            rw [annotated]
            exact .nested link ih split inside
              (last.resolve_left (by rintro rfl; contradiction)) dead
          simp only [link] at ok
          exact .direct (last_use _ _ _ ok)
termination_by tail.length

theorem nested_last_use
    : ∀ raw annotated,
        firstBorrow raw = some annotated
        → annotated.filter original = raw
          ∧ ∃ a tail,
              raw = a.issue :: a.bindChild :: tail ∧ NestedEnds a tail annotated := by
  intro raw out ok
  match raw with
  | [] | [_] => contradiction
  | x :: y :: tail =>
      obtain ⟨a,eq,step⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨rfl,rfl⟩ := parsed eq
      exact ⟨(placed (ends step)).2,a,tail,rfl,ends step⟩

theorem branch_ends
    : ∀ paths out,
        branchLoans paths = some out
        → out.map (·.filter original) = paths
          ∧ ∀ annotated ∈ out, ∃ a tail, NestedEnds a tail annotated := by
  intro paths out h
  unfold branchLoans at h
  induction paths generalizing out with
  | nil => cases h; exact ⟨rfl,by simp⟩
  | cons path paths ih =>
      rw [List.mapM_cons] at h
      obtain ⟨xs,first,more⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ys,rest,endEq⟩ := Option.bind_eq_some_iff.mp more
      cases endEq
      obtain ⟨erase,a,tail,_,place⟩ := nested_last_use path xs first
      obtain ⟨same,all⟩ := ih ys rest
      refine ⟨by simp [erase,same],?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|mem
      · exact ⟨a,tail,place⟩
      · exact all x mem

private def Retains (a : Loan) (xs : List Event) :=
  ∀ s : State,
    let final := (onLocal a.owner xs).foldl advance s
    a.key ∈ (if a.mutable then (final a.path).exclusive else (final a.path).shared)

private theorem issued {a : Loan} {rest : List Event} (diff : a.child ≠ a.owner)
    (other : ∀ e ∈ rest, e.1 ≠ a.owner)
    : Retains a (a.issue :: a.bindChild :: rest) := by
  have empty : rest.filter (fun e => e.1 == a.owner) = [] :=
    List.filter_eq_nil_iff.mpr (fun e mem h => other e mem (eq_of_beq h))
  intro s
  simp only [onLocal,Loan.issue,Loan.bindChild,List.filter_cons,empty]
  cases a.mutable <;> simp [diff,advance]

private theorem chain_live {n : Nat} {a : Loan} {tail : List Event} {loans : List Loan}
    (ok : returnedChain n a tail = some loans)
    : loans.head? = some a
      ∧ loans.map Loan.owner ++ [n] = a.owner :: loans.map Loan.child
      ∧ (∃ leaf, loans.getLast? = some leaf ∧ leaf.child = n)
      ∧ a.issue :: a.bindChild :: tail
        = loans.flatMap (fun b => [b.issue,b.bindChild]) ++ [(n,⟨[],.move⟩)]
      ∧ ∀ b ∈ loans, Retains b (a.issue :: a.bindChild :: tail) := by
  match tail with
  | [] => contradiction
  | [(i,⟨path,act⟩)] =>
      cases path <;> cases act <;> try contradiction
      rw [returnedChain] at ok
      split at ok
      next guard =>
        cases ok
        simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at guard
        obtain ⟨⟨rfl,child⟩,diff⟩ := guard
        refine ⟨rfl,by simp [child],⟨a,rfl,child⟩,rfl,?_⟩
        intro b mem
        cases List.mem_singleton.mp mem
        exact issued
          (by rw [child]; exact Ne.symm diff)
          (by intro e he; cases List.mem_singleton.mp he; exact Ne.symm diff)
      contradiction
  | x :: y :: rest =>
      rw [returnedChain] at ok
      obtain ⟨b,read,success⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨rfl,rfl⟩ := parsed read
      split at success
      next check =>
        cases step : returnedChain n b rest with
        | none => simp [step] at success
        | some more =>
            simp [step] at success
            subst loans
            obtain ⟨head,chain,⟨leaf,last,result⟩,raw,live⟩ := chain_live step
            have ne : more ≠ [] := by rintro rfl; contradiction
            simp only [Bool.and_eq_true,List.all_eq_true,bne_iff_ne] at check
            have link := check.1.2
            simp only [follows,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at link
            have diff : a.child ≠ a.owner := link.1.1.1.1.1
            have nextOwner : b.owner = a.child := link.1.1.1.1.2
            refine ⟨rfl,?_,⟨_,(List.getLast?_cons_of_ne_nil ne).trans last,result⟩,?_,?_⟩
            · simp [chain,nextOwner]
            · simp [raw]
            · intro d mem
              rcases List.mem_cons.mp mem with rfl|later
              · exact issued diff check.2
              · have away : d.owner ≠ a.owner := by
                  apply check.2 d.issue
                  rw [raw]
                  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨d,later,.head _⟩)
                intro s
                have next := live d later
                by_cases same : a.child = d.owner
                · simpa [onLocal,Loan.issue,Loan.bindChild,Ne.symm away,same]
                    using next (advance s a.bindChild.2)
                · simpa [onLocal,Loan.issue,Loan.bindChild,Ne.symm away,same] using next s
      contradiction
termination_by tail.length

/-- No early release. Each dependency remains in the state of its
    owner at return, so a write at the borrowed place is still blocked. -/
theorem returned_live
    : ∀ result input raw loans,
        returnedLoans result input raw = some loans
        → (∃ root,
            loans.head? = some root
            ∧ root.owner < result
            ∧ input root.owner root.mutable = true
            ∧ root.path.head? = some .behind
            ∧ loans.map Loan.owner ++ [result] = root.owner :: loans.map Loan.child)
          ∧ (∃ leaf, loans.getLast? = some leaf ∧ leaf.child = result)
          ∧ raw = loans.flatMap (fun a => [a.issue,a.bindChild]) ++ [(result,⟨[],.move⟩)]
          ∧ ∀ a ∈ loans,
              let final := (onLocal a.owner raw).foldl advance (fun _ => Borrow.available)
              a.key
                ∈ (if a.mutable then (final a.path).exclusive else (final a.path).shared)
              ∧ ¬ Allowed final ⟨a.path,.write⟩ := by
  intro result input raw loans ok
  match raw with
  | [] | [_] => contradiction
  | x :: y :: rest =>
      rw [returnedLoans] at ok
      obtain ⟨a,read,success⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨rfl,rfl⟩ := parsed read
      split at success
      next check =>
        simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at check
        obtain ⟨head,chain,last,raw,live⟩ := chain_live success
        refine ⟨⟨a,head,check.1.1,check.1.2,check.2,chain⟩,last,raw,?_⟩
        intro b mem
        have key := live b mem (fun _ => available)
        refine ⟨key,?_⟩
        intro write
        have empty := write.2 [] (by simp)
        rw [List.append_nil] at empty
        simp [empty.1,empty.2] at key
      contradiction

end Rust.Borrow.Places
