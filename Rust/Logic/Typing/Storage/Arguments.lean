-- Local: Gather arguments and recover the origins returned by Rust calls.
module

public import Rust.Logic.Typing.Storage.Slices
public import Rust.Logic.Typing.References.Operations

@[expose] public section
namespace Rust.Storage
open Rattle Rattle.Language Rattle.Sep.Statements Rattle.Denotation
open Rust.References Rust.Transfers Rust.Borrow.Places Rust.Borrow.Flow

variable {D : Declarations}

/-- Evaluate left to right without clobbering earlier arguments or stack
    addresses. A whole-slot load records its source for call contracts. -/
inductive Gather (F : Frame D) (args : RegisterTypes) (homes : Homes) (sources : Sources)
    : List Local → List Concrete → List Local → List Origin
      → List Borrow.Places.Event → (Body → Body) → Prop where
  | nil {used} : Gather F args homes sources used [] [] [] [] id
  | observe {i place path x c o action cs regs xs before used origins}
    : (ReadMode action ∨ action = .inspect ∨
        (action = .header ∧ Rattle.Typing.Side.behind ∉ path ∧
          variants_of D c = some [[.scalar .non_null,.scalar (.int (unsigned_word D.target))]])) →
      i < F.locals.length
      → Selection F homes sources i place path c o → Preserves homes x → x ∉ used
      → HasLayout D c → local_type F x = some c
      → Gather F args homes sources (x :: used) cs regs origins xs before
      → Gather F args homes sources used (c :: cs) (x :: regs) (o :: origins)
          ((i,⟨path,action⟩) :: xs)
          (fun tail => .assign x (.load place) ⨾ before tail)
  | literal {x c ty bits v cs regs xs before used origins}
    : Preserves homes x → x ∉ used → local_type F x = some c
      → scalar_value (context_for F) ty bits = some v → HasType D c v
      → Gather F args homes sources (x :: used) cs regs origins xs before
      → Gather F args homes sources used (c :: cs) (x :: regs)
          (.known v :: origins) xs
          (fun tail => .assign x (.operand (.constant ty bits)) ⨾ before tail)
  | slice {s root c indexFact lengthFact x move cs regs xs before used origins}
    : SliceAccess.Typed s F args homes sources root c indexFact lengthFact
      → (∀ j ∈ used, j ∉ s.scratch) → Preserves homes x → x ∉ used
      → local_type F x = some c
      → Gather F args homes sources (x :: used) cs regs origins xs before
      → Gather F args homes sources used (c :: cs) (x :: regs) (.value :: origins)
          ((s.index,⟨[],.copy⟩) :: (s.receiver,⟨[.behind,.left],readMode move⟩) :: xs)
          (fun tail => s.prepare (.assign x (.load s.place) ⨾ before tail))
  | through {root i cursor address pre place path c x move cs regs xs before used origins}
    : Through F args homes sources root i cursor address pre place path c → cursor ∉ used
      → Preserves homes x → x ∉ used → local_type F x = some c
      → Gather F args homes sources (x :: used) cs regs origins xs before
      → Gather F args homes sources used (c :: cs) (x :: regs) (.value :: origins)
          ((i,⟨pre ++ path,readMode move⟩) :: xs)
          (fun tail => followAt address cursor (.assign x (.load place) ⨾ before tail))

/-- A cell contract must be applied to the actual reference read from
    the designated root, at the indicated position in the argument list. -/
inductive CallSite (args : RegisterTypes) (origins : List Origin)
    : Callee → List Concrete → Concrete → Prop where
  | plain {callee params result}
    : args.calls callee params result → CallSite args origins callee params result
  | cell {site : CellCall}
    : site ∈ args.cellCalls → (site.loans.map Prod.snd).Nodup
      → (∀ n i, (n,i) ∈ site.loans → i ∈ args.roots ∧ origins[n]? = some (.root i))
      → CallSite args origins site.callee site.params site.result

/-- A result origin must follow from the contract for every input satisfying
    the gathered origins, including every possible return from the call. -/
inductive Returned (origins : List Origin) : ResultRule → Origin → Prop where
  | value {rule} : Returned origins rule .value
  | related {relation : List Value → Value → Prop} {o : Origin}
    : (∀ base vs w, Origins base origins vs → relation vs w → o.Holds base w)
      → Returned origins (.related relation) o
  | alias {n o} : origins[n]? = some o → Returned origins (.alias n) o
  | component {D c types os n i o}
    : origins[n]? = some (.product D c types os) → os[i]? = some o
      → Returned origins (.component n i) o

/-- Reporting calls only transfer the promised origin on success. -/
inductive Reported (origins : List Origin) (payload : Concrete)
    : ResultRule → Origin → Prop where
  | success {rule o}
    : Returned origins rule o → Reported origins payload (.reporting payload rule) o
  | value : Reported origins payload (.report payload) .value
  | alias {n o}
    : origins[n]? = some o → Reported origins payload (.reportAlias payload n) o

/-- The same callee and reporting ABI are used on both call outcomes. -/
inductive ReportCall (F : Frame D) (args : RegisterTypes) (homes : Homes)
    (origins : List Origin) (params : List Concrete) (output status : Concrete)
    (name : FunctionRef) (dst tag : Local) (o : Origin)
    : Prop where
  | declared {callee}
    : if_late name = none → (∀ l, callee_too_deep (context_for F) l name = false)
      → (∀ l, read_callee (context_for F) l name = some callee)
      → CallSite args origins callee params status
      → Reported origins output (args.returns callee) o → local_type F dst = some status
      → Preserves homes dst → local_type F tag = some (.scalar (.int .u32))
      → Preserves homes tag → dst ≠ tag
      → ReportCall F args homes origins params output status name dst tag o

end Rust.Storage
