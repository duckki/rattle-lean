-- Local: Classify scalar components separated by unsigned comparisons.
module

public import Rust.Proofs.Coverage.Ranges
public import Rust.Proofs.Coverage.Footprints

@[expose] public section
namespace Rust.Coverage
open Rattle Rattle.Language Rattle.Sep.Statements Rattle.Denotation
open Rust.Storage.Linear

namespace Control

def definitions : Statement → List (Local × Statement)
  | st@(.assign x _) | st@(.call x _ _) => [(x,st)]
  | _ => []

def branchTarget : Body → Option Nat
  | .seq (.assign _ (.operand (.constant (.int .u32) j))) .skip => some j
  | _ => none

end Control

namespace Linear

/-- A symbolic location within a home. Product projections retain
    their exact field trail under every substitution. -/
def homePath : Place → Option (Local × Trail)
  | .deref (.copy a) _ => some (a,[])
  | .field_of p 0 j => do
    let (a,path) ← homePath p
    return (a,path ++ [(0,j)])
  | _ => none

end Linear

namespace Ranges

variable {D : Declarations} {F : Frame D} {q : State} {i j x : Nat}

/-- Below this exclusive cutoff, a comparison has a single truth
    value. For equality the boundary itself is a distinct case. -/
def firstChange (op : BinaryOp) (n : Nat) : Nat :=
  match op with
  | .le | .gt => n + 1
  | _ => n

theorem compareBelow {op n a m} (cut : m < firstChange op n) (hi : a ≤ m) :
    compareNatural op a n = compareNatural op m n := by
  cases op <;> simp [compareNatural,firstChange] at * <;> omega

def determined (op : BinaryOp) (k : IntTy) (n : Nat) : Link → Option Bool
  | .number t m => if t = k then some (compareNatural op m n) else none
  | .lower t m =>
    if t = k ∧ cutoff op n ≤ m then some (compareNatural op m n) else none
  | .upper t m =>
    if t = k ∧ m < firstChange op n then some (compareNatural op m n) else none
  | _ => none

theorem determined_sound {op k n l ref bit path} (facts : q.Facts l) (link : q.links i path = some ref)
    (hit : determined op k n ref = some bit) :
    ∃ a, Storage.Linear.follow (l i) path = some (.int k (.pos a)) ∧ compareNatural op a n = bit := by
  unfold determined at hit
  split at hit
  · next t m =>
    split at hit <;> try contradiction
    subst_vars
    exact ⟨m,facts.number _ _ _ _ link,Option.some.inj hit⟩
  · next t m =>
    split at hit <;> try contradiction
    next h =>
      obtain ⟨rfl,cut⟩ := h
      obtain ⟨a,lo,get⟩ := facts.lower _ _ _ _ link
      exact ⟨a,get,(compareAbove cut lo).trans (Option.some.inj hit)⟩
  · next t m =>
    split at hit <;> try contradiction
    next h =>
      obtain ⟨rfl,cut⟩ := h
      obtain ⟨a,hi,get⟩ := facts.upper _ _ _ _ link
      exact ⟨a,get,(compareBelow cut hi).trans (Option.some.inj hit)⟩
  · contradiction

abbrev comparedLink := Results.resolveLink

theorem comparedLink_sound {op k n l ref bit fuel path} (facts : q.Facts l)
    (link : comparedLink q fuel i path = some ref) (hit : determined op k n ref = some bit) :
    ∃ a, Storage.Linear.follow (l i) path = some (.int k (.pos a)) ∧ compareNatural op a n = bit := by
  obtain ⟨j,trail,value,same⟩ := Results.resolveLink_sound facts link
  rw [same]
  exact determined_sound facts value hit

theorem predictComparison {op ty y k n ref bit}
    (cmp : compareOp op = true)
    (t : concrete (context_for F) ty = some (.scalar (.int k)))
    (bound : Denotation.read (context_for F) (Results.fixed q) y = some (.int k (.pos n)))
    (link : comparedLink q 8 i [] = some ref) (hit : determined op k n ref = some bit) :
    Predicts F q x (.assign x (.binary op ty (.copy i) y)) [.copy i,y]
      [.scalar (.int k),.scalar (.int k)] (some [.bool bit]) := by
  intro l vs v facts reads types result
  obtain ⟨a,left,rfl⟩ := comparedLink_sound facts link hit
  have hx : Denotation.read (context_for F) l (.copy i) = some (.int k (.pos a)) := left
  have hy := Results.fixed_read facts bound
  have ev := result _ rfl rfl
  simp [Language.traverse,hx,hy,Language.bind] at reads
  subst vs
  cases types with
  | cons first _ =>
    have value := evaluated cmp t hx hy first ev
    exact List.mem_singleton.mpr value

/-- A determined comparison can resolve a later branch without a
    finite list of possible left operands. -/
def prediction (frame : Frame D) (q : State) (x : Local) :
    (stmt : Statement) → (ops : List Operand) → (params : List Concrete) →
      Option (Results.Prediction frame q x stmt ops params)
  | .assign y (.binary op t (.copy i) right),ops,params => do
    match link : comparedLink q 8 i [], val : Denotation.read (context_for frame) (Results.fixed q) right with
    | some ref,some (.int k (.pos n)) =>
      if h : x = y ∧ ops = [.copy i,right] ∧ params = [.scalar (.int k),.scalar (.int k)] ∧
          compareOp op = true ∧ concrete (context_for frame) t = some (.scalar (.int k)) then
        match answer : Ranges.determined op k n ref with
        | some bit =>
          return ⟨some [.bool bit],⟨by
            obtain ⟨rfl,rfl,rfl,cmp,ty⟩ := h
            exact Ranges.predictComparison cmp ty val link answer⟩⟩
        | none => none
      else none
    | _,_ => none
  | _,_,_ => none

def pieces (trail : Trail) (k : IntTy) (cut : Nat) : List SavedLinks :=
  [[(trail,.lower k cut)]] ++ (List.range cut).map fun n => [(trail,.number k n)]

def boolPieces (trail : Trail) : List SavedLinks :=
  [false,true].map fun b => [(trail,.literal (.bool b))]

theorem coversBool {c off trail}
    (part : Storage.ExactPart D c off (.scalar .bool) trail) :
    SavedLinks.Cover D c (boolPieces trail) := by
  intro v ty
  obtain ⟨w,hw,same,_⟩ := part v ty
  obtain ⟨b,rfl⟩ := bool_of_type hw
  refine ⟨[(trail,.literal (.bool b))],List.mem_map.mpr ⟨b,by cases b <;> simp,rfl⟩,?_⟩
  intro item mem
  cases List.mem_singleton.mp mem
  simpa [Storage.Linear.follow,Link.describes] using same []

/-- A field of an unsigned integer type gives a finite cover even if
    the enclosing product and the field offset vary by substitution. -/
theorem coversField {c off parent trail k cut}
    (part : Storage.ExactPart D c off parent trail)
    (field : Rust.Transfers.FieldType D parent j (.scalar (.int k)))
    (unsigned : is_signed k = false) :
    SavedLinks.Cover D c (pieces (trail ++ [(0,j)]) k cut) := by
  intro v ty
  obtain ⟨w,hw,same,_⟩ := part v ty
  obtain ⟨fields,u,rfl,get,typed⟩ := Rust.Transfers.field_value field hw
  obtain ⟨a,rfl⟩ := natural unsigned typed
  have here : Storage.Linear.follow (some v) (trail ++ [(0,j)]) = some (.int k (.pos a)) := by
    rw [same]
    simp [Storage.Linear.follow,get]
  by_cases lt : a < cut
  · refine ⟨[(trail ++ [(0,j)],.number k a)],List.mem_cons_of_mem _ ?_,?_⟩
    · exact List.mem_map.mpr ⟨a,List.mem_range.mpr lt,rfl⟩
    intro item mem
    cases List.mem_singleton.mp mem
    exact here
  · refine ⟨_,List.Mem.head _,?_⟩
    intro item mem
    cases List.mem_singleton.mp mem
    exact ⟨a,Nat.le_of_not_lt lt,here⟩

theorem integerField {c k} (shape : Payload D (start 0) 0 c j (.scalar (.int k)) 0) :
    Rust.Transfers.FieldType D c j (.scalar (.int k)) := by
  cases shape with
  | product field => exact field
  | raw _ h | nonzero _ _ h => cases h
  | selected link => contradiction

/-- Trace a comparison operand back through register definitions. This
    suggests the component to split when reading the stack. Every load,
    extraction, comparison and successor is checked separately. -/
structure Component where
  reg : Local
  place : Place
  field : Nat
  home : Local
  trail : Trail
deriving DecidableEq

def component : List (Local × Statement) → Local → Trail → Option Component
  | [],_,_ => none
  | (x,st) :: rest,i,path => do
    if x != i then return ← component rest i path
    match st,path with
    | .assign _ (.operand (.copy r)),_ => component rest r path
    | .assign _ (.extract (.copy r) k j),_ => component rest r ((k,j) :: path)
    | .assign _ (.construct _ k ops),(tag,j) :: tail =>
      guard (k == tag)
      let .copy r ← ops[j]? | none
      component rest r tail
    | .assign _ (.load place),[(0,j)] =>
      let (a,trail) ← Linear.homePath place
      return ⟨i,place,j,a,trail ++ [(0,j)]⟩
    | _,_ => none

structure Test where
  source : Component
  op : BinaryOp
  bound : Nat
  yes : Nat
  no : Nat

def branch : Body → Option (Local × Nat × Nat)
  | .seq (.cond (.copy x) yes no) .skip => do
    return (x,← Control.branchTarget yes,← Control.branchTarget no)
  | .seq _ rest => branch rest
  | .skip => none

def boolBranch (reg : Local) : Body → Option (Nat × Nat)
  | .seq (.cond (.copy x) yes no) .skip => do
    guard (reg == x)
    return (← Control.branchTarget yes,← Control.branchTarget no)
  | _ => none

/-- A direct test of a Boolean loaded from a stack component. -/
def storedTest : Body → Option ((Local × Trail) × Nat × Nat)
  | .seq (.assign x (.load p)) rest => do
    if let some targets := boolBranch x rest then return (← Linear.homePath p,targets)
    storedTest rest
  | .seq _ rest => storedTest rest
  | .skip => none

def inspectTest (code : Body) : Option Test := do
  let (flag,yes,no) ← branch code
  let defs := (Footprints.gather Control.definitions code).reverse
  let (_, .assign _ (.binary op .usize (.copy i) (.constant .usize n))) :: before :=
    defs.dropWhile (fun d => d.1 != flag) | none
  guard (compareOp op && yes != no && cutoff op n ≤ 8)
  return ⟨← component before i [],op,n,yes,no⟩

/-- Only propose a postcondition when exactly one of the covering
    classes leads to that successor. -/
def Test.offers (D : Declarations) (t : Test) : List (Nat × (Local × Trail) × Link) :=
  let p := t.source
  let outputs := (pieces p.trail (word D) (cutoff t.op t.bound)).filterMap fun fields => do
    let [(_,link)] := fields | none
    let bit ← determined t.op (word D) t.bound link
    return (if bit then t.yes else t.no,(p.home,p.trail),link)
  outputs.filter fun e => outputs.countP (fun u => u.1 == e.1) == 1

end Ranges
end Rust.Coverage
