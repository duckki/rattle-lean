-- Local: Transport numeric facts across substitutions of a Rattle body.
module

public import Rust.Proofs.Coverage.Substitution
public import Rust.Proofs.Coverage.RangePlan

@[expose] public section
namespace Rust.Coverage.Symbolic.Numeric
open Rattle Rattle.Language Rattle.Denotation Rattle.Sep.Statements
open Rust.Storage.Linear Rust.References

variable {D : Declarations} {q : State} {x i : Local} {a b : Operand} {t : Ty}

def independent : Operand → Bool
  | .copy _ => true
  | .constant ty _ => closed ty

theorem reads (F G : Frame D) (l : Locals) (h : independent a) :
    Denotation.read (context_for F) l a = Denotation.read (context_for G) l a := by
  cases a with
  | copy => rfl
  | constant ty n =>
    simp only [Denotation.read,scalar_value,has_type,type_layout,concrete,context_for,
      closed_eq D.target F.environment G.environment (t := ty) h]

theorem binary (F G : Frame D) (l : Locals) (op : BinaryOp) (ty : closed t)
    (left : independent a) (right : independent b) :
    evaluate (context_for F) l (.binary op t a b) =
    evaluate (context_for G) l (.binary op t a b) := by
  simp only [evaluate,read_as,reads F G l left,reads F G l right]
  simp only [has_type,type_layout,concrete,context_for,closed_eq D.target F.environment G.environment ty]

/-- Only the integer operand of a difference can consult the type
    environment. The register facts and the bound concern actual values. -/
def difference (F : Frame D) (q : State) (x i : Local) (b : Operand) :
    Option (Σ r, PLift (∀ G : Frame D, Ranges.Difference G q x i b r)) := do
  let ⟨r,h⟩ ← Ranges.difference F q x i b
  if ok : independent b then
    return ⟨r,⟨fun G l facts => by
      rw [reads G F l ok]
      exact h.down l facts⟩⟩
  else none

/-- The witness frame proposes useful splits. Their classification
    proof works in every frame, including those where the size and
    representation of the containing product change. -/
def classify (F : Frame D) (q : State) (x : Local) (tail : Body) :
    (stmt : Statement) → (ops : List Operand) → (types : List Ty) →
    Option (Σ groups, PLift (∀ G : Frame D,
      Classifies G q x stmt ops (types.map (resolve G)) groups))
  | .assign dst (.operand (.copy i)),ops,_ => do
    let .seq (.assign y (.extract (.copy a) k j)) after := tail | none
    guard (a == x && !Ranges.keep q i [(k,j)] y after)
    guard (local_type F y = some (.scalar (.int (Ranges.word D))))
    if h : dst = x ∧ ops = [.copy i] ∧ i ≠ x then
      return ⟨[[.same x [(k,j)] i [(k,j)]]],⟨fun _ => by
        rw [h.1,h.2.1]; exact Ranges.copy h.2.2⟩⟩
    else none
  | .assign dst (.extract (.copy i) k j),ops,_ => do
    guard (!Ranges.keep q i [(k,j)] x tail)
    guard (local_type F x = some (.scalar (.int (Ranges.word D))))
    if h : dst = x ∧ ops = [.copy i] ∧ i ≠ x then
      return ⟨[[.same x [] i [(k,j)]]],⟨fun _ => by
        rw [h.1,h.2.1]; exact Ranges.field h.2.2⟩⟩
    else none
  | .assign dst (.binary op ty left right),ops,types => do
    let ⟨groups,split⟩ ← Ranges.classify F q x tail (.assign dst (.binary op ty left right))
      ops (types.map (resolve F))
    if ok : dst = x ∧ ops = [left,right] ∧ types = [ty,ty] ∧
        closed ty = true ∧ independent left = true ∧ independent right = true ∧
        (concrete_type D.target F.environment ty).isSome = true then
      return ⟨groups,⟨fun G => by
        obtain ⟨rfl,rfl,rfl,closedTy,leftOk,rightOk,resolved⟩ := ok
        intro l vs v facts input typed output
        refine split.down l vs v facts ?_ ?_ ?_
        · simpa only [Language.traverse,reads F G l leftOk,reads F G l rightOk] using input
        · obtain ⟨c,eq⟩ := Option.isSome_iff_exists.mp resolved
          have target := (closed_eq D.target G.environment F.environment closedTy).trans eq
          simpa only [List.map_cons,List.map_nil,resolve_eq (F := F) eq,resolve_eq (F := G) target] using typed
        · intro rv eq _
          cases eq
          rw [binary F G l op closedTy leftOk rightOk]
          exact output _ rfl rfl⟩⟩
    else none
  | _,_,_ => none

/-- Transport a fact about a component to another occurrence of the
    same immutable value. A relative bound also needs the old register
    to be live. None of these observations grants a new read permission. -/
def transport (q : State) (xs : List Local) (i : Local) (path : Trail) :
    Option (Σ r : Refinement,
      PLift (∀ l, q.Facts l → q.Agreement l → r.holds q.live l)) := do
  let .parameter key true ← q.links i [] | none
  if here : q.live i = true ∧ q.links i [] = some (.parameter key true) then
    for j in xs do
      if old : j ≠ i ∧ q.live j = true ∧ q.links j [] = some (.parameter key true) then
        let stronger := match q.links i path,q.links j path with
          | some (.number ..),_ => false
          | some (.lower _ m),some (.lower _ n) => decide (m < n)
          | _,_ => true
        if stronger then
          match hit : q.links j path with
          | some (.lower k m) =>
            return ⟨.lower i path k m,⟨fun l facts equal => by
              refine ⟨here.1,?_⟩
              rw [equal i j key here.2 old.2.2]
              exact facts.lower j path k m hit⟩⟩
          | some (.number k n) =>
            return ⟨.number i path k n,⟨fun l facts equal => by
              refine ⟨here.1,?_⟩
              rw [equal i j key here.2 old.2.2]
              exact facts.number j path k n hit⟩⟩
          | _ => pure ()
        for x in xs do
          if let some (.distance _ _ k d) := q.links x [] then
            if bound : q.live x = true ∧ q.links x [] = some (.distance j path k d) then
              return ⟨.distance x i path k d,⟨fun l facts equal => by
                refine ⟨bound.1,fun _ => ?_⟩
                rw [equal i j key here.2 old.2.2]
                exact facts.distance x [] j path k d bound.2 old.2.1⟩⟩
    none
  else none

end Rust.Coverage.Symbolic.Numeric

namespace Rust.Coverage.Symbolic
open Rattle Rattle.Language Rattle.Denotation Rattle.Sep.Statements
open Rust.Storage.Linear Rust.References

variable {D : Declarations}

/-- The contract fixes the header, element binder, permission and
    indexing policy. The element layout is resolved at each use. -/
structure RegionInput where
  root : Local
  ty : Ty
  exclusive : Bool
  indexing : ElementIndexing
  scales : List Nat := []
deriving DecidableEq

def RegionInput.view (input : RegionInput) (F : Frame D) : RegionView :=
  ⟨[(0,0)],[(0,1)],resolve F input.ty,some input.exclusive,input.indexing,none,[]⟩

def regionInputs (inputs : List RegionInput) (F : Frame D) :=
  inputs.map fun r => (r.root,r.view F)

/-- Changing a substitution cannot change which parameters are indexed. -/
theorem sameRegions (inputs : List RegionInput) (F G : Frame D) (taken : List Local) :
    indexedInputs {RegisterTypes.empty with regions := regionInputs inputs F} taken =
      indexedInputs {RegisterTypes.empty with regions := regionInputs inputs G} taken := by
  have eq : ∀ i, ((regionInputs inputs F).lookup i).isSome =
      ((regionInputs inputs G).lookup i).isSome := by
    intro i
    induction inputs with
    | nil => rfl
    | cons r rs ih =>
      simp only [regionInputs,List.map_cons,List.lookup_cons] at *
      split <;> simp_all
  simp only [indexedInputs,regionInputs,List.isEmpty_map]
  simp only [regionInputs] at eq
  congr 1
  exact congrArg (fun pred => taken.filter pred)
    (funext fun i => congrArg (fun b => b && (RegisterTypes.empty.fixedCells.lookup i).isNone) (eq i))

/-- Exact displacements need an unambiguous stride and a product
    representable in both the source and destination integer types. -/
abbrev FitsScale (D : Declarations) (size n : Nat) :=
  0 < size ∧ fits (unsigned_word D.target) (.pos size) = true ∧
  fits (unsigned_word D.target) (.pos n) = true ∧
  fits (unsigned_word D.target) (.pos (n * size)) = true ∧
  fits (signed_word D.target) (.pos (n * size)) = true

def RegionInput.valid (r : RegionInput) (F : Frame D) (args : RegisterTypes) :=
  (r.root,r.view F) ∈ args.regions ∧
    concrete (context_for F) r.ty = some (resolve F r.ty) ∧ HasLayout D (resolve F r.ty) ∧
    ∀ n ∈ r.scales, FitsScale D (layout_for D (resolve F r.ty)).size n

def RegionInput.certify (r : RegionInput) (F : Frame D) (args : RegisterTypes) :
    Option (PLift (r.valid F args)) := do
  if ok : (r.root,r.view F) ∈ args.regions ∧
      concrete (context_for F) r.ty = some (resolve F r.ty) ∧
      (layout_of D (resolve F r.ty)).isSome = true ∧
      ∀ n ∈ r.scales, FitsScale D (layout_for D (resolve F r.ty)).size n then
    return ⟨ok.1,ok.2.1,Linear.valid ok.2.2.1,ok.2.2.2⟩
  else none

/-- The pending source location is common to all element strides.
    Forget the computed displacement before rejoining symbolic replay. -/
def afterCursor (q : State) (x i : Local) (path : Borrow.Places.Path) :=
  {q.readAt i path x with computed := enable q.computed x, pending := [(x,i,path)]}

theorem afterCursor_sound {F : Frame D} {q : State} {x i idx n : Local} {args edge hs path xs tail}
    {r : RegionView}
    (rest : Segment F args n edge hs (afterCursor q x i path) xs tail) :
    Segment F args n edge hs (q.cursor x i r (unsigned_word D.target)
      (layout_for D r.element).size path (q.regionPosition i idx r)) xs tail := by
  refine .weakenLinks (links := q.install x untracked) ?_ rest
  intro j trail link eq
  change q.install x _ j trail = some link
  by_cases e : j = x
  · simp [State.install,e,untracked] at eq
  · simpa only [State.install,e,↓reduceIte] using eq

end Rust.Coverage.Symbolic
