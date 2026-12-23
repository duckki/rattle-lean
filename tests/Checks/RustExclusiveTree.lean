-- Local: Rust 1.100.1 moves a recursive tree with independently owned mutable leaves.
import Rust.Proofs.Coverage.Owned
import Rust.Proofs.BorrowSafety.Families

namespace Tests.Rust.ExclusiveTree
open Rust.Borrow Rust.Borrow.Flow Rust.Borrow.Places Rust.Translation Rust.Coverage
open Miri.MIR
set_option maxHeartbeats 5000000

private def take (i : Nat) := Operand.Move ⟨i,#[]⟩
private def info : SourceInfo := ⟨⟨0⟩,0⟩

private def item (name : String) (arity : Nat) (locals : Array Nat) (v : Rvalue)
    : Rust.MIR.Function :=
  ⟨
    name,
    0,
    #[.int .u8,.ref .Mut 0,.boxed 3,.aggregate (.adt "Tree" [1,2]) [1,2,2]],
    ⟨
      .Runtime .Optimized,
      arity,
      none,
      locals,
      #[⟨#[⟨info,.Assign ⟨0,#[]⟩ v⟩],⟨info,.Return⟩,false⟩]
    ⟩,
    #[]
  ⟩

def identityBody := item "identity" 1 #[3,3] (.Use (take 1) .Yes)

def packBody : Rust.MIR.Function :=
  let invoke :=
    TerminatorKind.Call (.Constant ⟨⟨0⟩,none,.Val .ZeroSized 4⟩)
      #[⟨⟨0⟩,.Copy ⟨1,#[]⟩⟩] ⟨0,#[]⟩ (some 1) .Continue .Normal ⟨0⟩
  ⟨
    "pack",
    0,
    #[
      .boxed 3,
      .int .u8,
      .ref .Mut 1,
      .aggregate (.adt "Tree" [1,2]) [2,0,0],
      .fnDef (.boxNew 3)
    ],
    ⟨
      .Runtime .Optimized,
      1,
      none,
      #[0,3],
      #[⟨#[],⟨info,invoke⟩,false⟩,⟨#[],⟨info,.Return⟩,false⟩]
    ⟩,
    #[]
  ⟩

def crate :=
  #[
    identityBody,
    packBody,
    item "Tree::Leaf" 1 #[3,1] (.Aggregate (.Adt 7 0 #[] none none) #[take 1]),
    item "Tree::Node" 2 #[3,2,2] (.Aggregate (.Adt 7 1 #[] none none) #[take 1,take 2])
  ]

-- Rust prints the last use in Box::new as Copy. The original tree
-- is consumed. The common lifetime belongs to every input subtree.
def facts (i : Nat) : BorrowEvidence where
  permissions _ _ := ⟨False,False⟩
  outlives j := j < (if i = 3 then 2 else 1)
  info :=
    {
      moved := fun b k => i == 1 && b == 0 && k == 0,
      regions := {region := fun _ => some 0}
    }

private def projected (i : Nat) := (facts i).project crate i
private def src (i : Nat) := (projected i).metadata
private def arg (i : Nat) : Input := ⟨(i,[]),true⟩
private def child (i : Nat) : Path := .right :: field i ++ field 1
private def paths := [field 0, child 0, child 1]

private def transport (pre : Path) : Route :=
  ⟨[arg 0],(1,[]),paths.map (fun p => ((0,p),(1,pre ++ p))),[],[],[],none⟩

private def node : Route :=
  ⟨
    [arg 0,arg 1],(2,[]),
    [((0,field 1),(2,child 0)),((1,field 1),(2,child 1))],[],
    [(2,field 0)],[],
    none
  ⟩

theorem linked : LinkedFrames crate := (frame_check _).mp (by decide +kernel)

deriving instance DecidableEq for Origin

private def input (s : Slot) : Origin := ⟨some (.input s),[],true⟩

private theorem live (e : Environment) (s : Slot) : Ready e (input s) :=
  ⟨rfl,by simp [input]⟩

private theorem incoming (s : Source) (n : Nat) (a : Slot) (lt : a.1 < n)
    (k : s.kind a = some true)
    : (initialAt s n).lookup a = some (input a) := by simp [initialAt,lt,k,input]

theorem source_checked : SourceChecked crate facts := by
  apply owned_coverage _ _ (by decide +kernel)
  intro i raw atIndex
  have hi := (Array.getElem?_eq_some_iff.mp atIndex).choose
  change i < 4 at hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl <;>
    cases atIndex <;> exact fun _ lt => lt

theorem covered : LinkedCrateCoverage crate facts :=
  linked_coverage_of_source_checked _ _ linked source_checked

theorem open_covered (env) : OpenCrateCoverage crate env facts :=
  open_coverage_of_source_checked _ _ source_checked env

def layout : Family.Layout := ⟨[(3,field 0,true)],[(3,child 0,3),(3,child 1,3)]⟩

example : exclusiveFamily identityBody 3 = some layout := by decide +kernel
example : exclusiveFamily packBody 3 = some layout := by decide +kernel

theorem unbounded (n : Nat)
    : ∃ p, Family.Leaf layout 3 (3,field 0,true) p ∧ n ≤ p.length :=
  family_unbounded layout 3 (child 0) (3,field 0,true) (field 0)
    (.step (edge := child 0) (p := []) (.head _) (.stop 3)) (by decide) (.here (.head _))
    n

-- Every possible leaf of the input tree is returned at the identical
-- suffix. Allocation adds the box payload prefix, never a new origin.
private def result (i n : Nat) (r : Route) :=
  Flow.update (initialAt (src i) n) (.route r)

theorem leaves (i : Nat) (pre p : Path)
    (op : (i = 0 ∧ pre = []) ∨ (i = 1 ∧ pre = field 1))
    (atLeaf : Family.Leaf layout 3 (3,field 0,true) p)
    : ∃ base tail,
        p = base ++ tail
        ∧ Family.Owns (result i 1 (transport pre)) (1,pre ++ base) tail (0,p)
        ∧ (result i 1 (transport pre)).lookup (0,base) = none := by
  obtain ⟨base,tail,mem,rfl⟩ : ∃ base tail, base ∈ paths ∧ p = base ++ tail := by
    cases atLeaf with
    | here _ => exact ⟨field 0,[],.head _,rfl⟩
    | branch edge _ =>
        simp [layout] at edge
        rcases edge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact ⟨child 0,_,by simp [paths],rfl⟩
        · exact ⟨child 1,_,by simp [paths],rfl⟩
  refine ⟨base,tail,rfl,?_,?_⟩
  · refine ⟨?_,input (0,base),(0,base),?_,live _ _,rfl,rfl⟩
    all_goals
      simp [paths] at mem
      rcases op with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        rcases mem with rfl|rfl|rfl <;> decide +kernel
  · simp [paths] at mem
    rcases op with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases mem with rfl|rfl|rfl <;> decide +kernel

-- Node has two separately owned inputs. The result keeps both indices.
theorem branch_origin (i : Nat) (lt : i < 2) (p : Path)
    : Family.Owns (result 3 2 node) (2,child i) p (i,field 1 ++ p)
      ∧ (result 3 2 node).lookup (i,field 1) = none := by
  have allowed := Owned.can (src 3) 2 node (by decide +kernel)
  let fs := ((routeInput crate[3]).map Prod.snd).getD []
  have guardOK : familyRoute fs node = true := by decide +kernel
  have branch : fs.lookup (i,field 1) = some (3,3,field 0,true) ∧ ((i,field 1),(2,child i)) ∈ node.links ∧
      (src 3).kind (i,field 1) = some true := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> decide +kernel
  have pass := family_move fs node _ _ _ _ _ guardOK branch.1 branch.2.1 allowed (by decide)
  refine ⟨(pass.1 _ _).mpr ?_,pass.2 (fun sub => ?_)⟩
  · exact ⟨rfl,input (i,field 1),(i,field 1),incoming _ _ _ lt branch.2.2,live _ _,rfl,rfl⟩
  · have eq : 2 = i := sub.1
    omega

-- The transfer must be a move even when rustc prints Copy.
example : routesAt packBody {} 0 = none := by decide +kernel

private def nodeFamilies := ((routeInput crate[3]).map Prod.snd).getD []

-- Reusing a single child, merging both, synthesizing the family or
-- supplying an ordinary scalar reference are all rejected.
example
    : familyRoute nodeFamilies
        {
          node with
            links :=
              [((0,field 1),(2,child 0)),((0,field 1),(2,child 1))]
        }
      = false := by decide +kernel

example
    : familyRoute nodeFamilies
        {
          node with
            links :=
              [((0,field 1),(2,child 0)),((1,field 1),(2,child 0))]
        }
      = false := by decide +kernel

example
    : familyRoute nodeFamilies
        {
          node with
            constants :=
              [((2,child 0),.fresh)]
        }
      = false := by decide +kernel

example
    : familyRoute nodeFamilies
        {
          node with
            links :=
              [((0,[]),(2,child 0))]
        }
      = false := by decide +kernel

-- Changing only the last input region rules out every placement
-- of loan ends. The first child cannot justify its sibling.
private def different (i : Nat) : BorrowEvidence :=
  let e := facts i
  {
    e with
      info :=
        {
          e.info with
            regions :=
              {region := fun s => if s.1 == 1 then some 1 else some 0}
        }
  }

theorem missing_bound : ¬ LinkedCrateCoverage crate different := by
  intro all
  obtain ⟨f,get,safe⟩ := all.2 3 (by decide)
  have ok := first_route _ _ safe [(0,node)] (by decide +kernel) node (.head _)
  have link := (ok.2.2.2.2.1 (1,field 1) (2,child 1) (.tail _ (.head _))).2.2
  have arity : f.parameters.length = 2 := by
    obtain ⟨g,found,eq,_⟩ := linked.2 3 crate[3] rfl
    cases Option.some.inj (get.symm.trans found)
    exact eq
  rw [Flow.initial,arity] at link
  obtain ⟨o,_,lookup,_,_,_,region,_⟩ := link
  have h : o = input (1,field 1) := Option.some.inj (lookup.symm.trans (by decide +kernel))
  subst o
  let regions : Regions := {region := fun s => if s.1 == 1 then some 1 else some 0}
  change regions.Satisfies (some (.input (1,field 1))) (some 0) at region
  obtain ⟨a,e,lt⟩ := region
  have only (x y : Nat) (h : Outlives regions x y) : x = y := by
    induction h with
    | refl => rfl
    | declared h => contradiction
    | trans _ _ left right => exact left.trans right
  have eq := only _ _ lt
  subst a
  change some (1 : Nat) = some 0 at e
  contradiction

-- Keep the precise three-item crate that defeated finite enumeration.
-- Adding pack changes the constructor IDs in the printed MIR.
namespace Original

def crate :=
  #[
    identityBody,
    item "Tree::Leaf" 1 #[3,1] (.Aggregate (.Adt 6 0 #[] none none) #[take 1]),
    item "Tree::Node" 2 #[3,2,2] (.Aggregate (.Adt 6 1 #[] none none) #[take 1,take 2])
  ]

def facts (i : Nat) := Tests.Rust.ExclusiveTree.facts (if i = 0 then 0 else i + 1)

theorem source_checked : SourceChecked crate facts := by
  apply owned_coverage _ _ (by decide +kernel)
  intro i raw atIndex
  have hi := (Array.getElem?_eq_some_iff.mp atIndex).choose
  change i < 3 at hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
    cases atIndex <;> exact fun _ lt => lt

theorem covered : LinkedCrateCoverage crate facts :=
  linked_coverage_of_source_checked _ _ ((frame_check _).mp (by decide +kernel))
    source_checked

theorem open_covered (env) : OpenCrateCoverage crate env facts :=
  open_coverage_of_source_checked _ _ source_checked env

end Original

-- A different declaration puts the recursive owner before the
-- reference and admits an empty variant. No tree-specific metadata.
namespace Chain

private def shapeOf (f : Rust.MIR.Function) :=
  {f with types := #[.boxed 3,.int .u8,.ref .Mut 1,.aggregate (.adt "Chain" [0,2]) [0,2]]}

def crate :=
  #[
    shapeOf (item "relay" 1 #[3,3] (.Use (take 1) .Yes)),
    shapeOf
      (item "Chain::Cons" 2 #[3,0,2]
        (.Aggregate (.Adt 5 1 #[] none none) #[take 1,take 2]))
  ]

private def value : Path := .right :: field 1
def layout : Family.Layout := ⟨[(3,value,true)],[(3,child 0,3)]⟩

example : exclusiveFamily crate[0] 3 = some layout := by decide +kernel

-- A second lifetime-bearing field needs its own bound. Even when it
-- comes last, never silently include it in the first field's family.
private def twoRefs : Rust.MIR.Function :=
  {
    crate[0] with
      types := #[.boxed 3,.int .u8,.ref .Mut 1,.aggregate (.adt "PairList" [0,3]) [0,2,2]]
  }

example
    : exclusiveFamily twoRefs 3
      = some ⟨[(3,value,true),(3,.right :: field 2,true)],[(3,child 0,3)]⟩ := by
  decide +kernel

example : (routeInput twoRefs).isSome = true := by decide +kernel

example (n : Nat) : ∃ p, Family.Leaf layout 3 (3,value,true) p ∧ n ≤ p.length :=
  family_unbounded layout 3 (child 0) (3,value,true) value
    (.step (edge := child 0) (p := []) (.head _) (.stop 3)) (by decide) (.here (.head _))
    n

def facts (i : Nat) : BorrowEvidence where
  permissions _ _ := ⟨False,False⟩
  outlives j := j < i + 1
  info := {regions := {region := fun _ => some 0}}

theorem source_checked : SourceChecked crate facts := by
  apply owned_coverage _ _ (by decide +kernel)
  intro i raw atIndex
  have hi := (Array.getElem?_eq_some_iff.mp atIndex).choose
  change i < 2 at hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;>
    cases atIndex <;> exact fun _ lt => lt

theorem covered : LinkedCrateCoverage crate facts :=
  linked_coverage_of_source_checked _ _ ((frame_check _).mp (by decide +kernel))
    source_checked

theorem open_covered (env) : OpenCrateCoverage crate env facts :=
  open_coverage_of_source_checked _ _ source_checked env

end Chain

end Tests.Rust.ExclusiveTree
