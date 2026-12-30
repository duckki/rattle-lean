-- Local: Transport pointer equalities through Rattle products and copies.
module

public import Rust.Logic.Typing.Storage.Linear
public import Rust.Proofs.Compatibility.Transfers.Safety
public import Rust.Proofs.Typing.References.Operations

@[expose] public section
namespace Rust.Storage.Linear
open Rattle Rattle.Language Rattle.Denotation Rattle.Sep.Statements Rust.References

/-- Each component retains a previous register value, including
    provenance, a constructor tag, or a literal supplied by the program. -/
def Copied (q : State) (l : Locals) (refs : Aliases) (v : Value) :=
  ∀ path ref, refs path = some ref →
    (∃ i source, q.links i source = some ref ∧ follow (l i) source = follow (some v) path) ∨
    (∃ c k fs, follow (some v) path = some (.aggregate c k fs) ∧
      ref = .variant (to_bits .u32 (.pos k))) ∨
    ∃ w, follow (some v) path = some w ∧ ref = .literal w

variable {q : State} {l : Locals} {v : Value} {ctx : Context}

theorem restoreNonNull {D : Declarations} {p : Pointer} (nonzero : p.address ≠ 0)
    (typed : HasType D (.scalar .raw_pointer) (.ptr p)) :
    HasType D (.scalar .non_null) (.ptr p) := by
  obtain ⟨_,bytes,enc⟩ := typed
  refine ⟨rfl,bytes,?_⟩
  change only_if (leb 0 p.address && ltb p.address (address_space D.target)) _ = some _ at enc
  change only_if (leb 1 p.address && ltb p.address (address_space D.target)) _ = some _
  have lo : leb 1 p.address = true := by simp [leb]; omega
  rw [lo]
  exact enc

open Rust.Transfers in
theorem Payload.value {D : Declarations} {i parent j c k} (shape : Payload D q i parent j c k)
    (typed : HasType D parent v) (val : l i = some v)
    (facts : q.Facts l) :
    ∃ fields w, v = .aggregate parent k fields ∧ (from_values fields)[j]? = some w ∧
      HasType D c w := by
  cases shape with
  | product field => exact field_value field typed
  | raw field eq =>
    obtain ⟨fs,w,tag,get,ptr⟩ := field_value field typed
    exact ⟨fs,w,tag,get,eq.symm ▸ eraseNonNull ptr⟩
  | nonzero field link eq =>
    obtain ⟨fs,w,rfl,get,ptr⟩ := field_value field typed
    obtain ⟨p,atField,nz⟩ := facts.nonzero i _ link
    simp [val,follow,get] at atField
    subst w
    exact ⟨fs,_,rfl,get,eq.symm ▸ restoreNonNull nz ptr⟩
  | selected link layout bound hit get child =>
    obtain ⟨own,tag,vs,eq,bits⟩ := facts.selected i _ link
    cases Option.some.inj (val.symm.trans eq)
    obtain ⟨_, bytes, enc⟩ := typed
    simp only [layout_for, layout, Option.getD_some, aggregate_layout] at enc
    by_cases same : own = parent
    · subst own
      simp only [same_type, decide_true, Bool.cond_true, encode_variant] at enc
      obtain ⟨fields, actual, more⟩ := Option.bind_eq_some_iff.mp enc
      obtain ⟨data, good, _⟩ := Option.bind_eq_some_iff.mp more
      have lt := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp actual).choose bound
      change tag % (2 ^ 32) = k at bits
      rw [Nat.mod_eq_of_lt lt] at bits
      subst k
      cases Option.some.inj (actual.symm.trans hit)
      obtain ⟨w,idx,encoded⟩ := encoded_field get good
      refine ⟨vs,w,rfl,idx,?_⟩
      simpa [HasType,HasLayout,layout_for,child] using encoded
    · simp [same_type,same] at enc

theorem Copied.none : Copied q l untracked v := by
  intro path ref h
  contradiction

private theorem operand {op : Operand} (read : Denotation.read ctx l op = some v) :
    Copied q l (q.operandLinks op) v := by
  cases op with
  | copy i => exact fun path _ eq => .inl ⟨i,path,eq,by rw [show l i = some v from read]⟩
  | constant => exact Copied.none

private theorem element {ops vs op} {j : Nat}
    (get : Language.traverse (Denotation.read ctx l) ops = some vs) (atIndex : ops[j]? = some op) :
    ∃ w, vs[j]? = some w ∧ Denotation.read ctx l op = some w := by
  induction ops generalizing vs j with
  | nil => simp at atIndex
  | cons a ops ih =>
    cases ha : Denotation.read ctx l a <;>
      cases rest : Language.traverse (Denotation.read ctx l) ops <;>
      simp [Language.traverse,ha,rest,Language.bind] at get
    subst vs
    cases j with
    | zero => simp at atIndex; subst op; exact ⟨_,rfl,ha⟩
    | succ j => simp only [List.getElem?_cons_succ] at atIndex ⊢; exact ih rest atIndex

private theorem immediate_read {t n w}
    (read : Denotation.read ctx l (.constant t n) = some v) (hit : immediate t n = some w) :
    v = w := by
  cases t <;> simp only [immediate] at hit <;> try contradiction
  all_goals
    cases hit
    simp only [Denotation.read,scalar_value,concrete,concrete_type,Language.bind,constant_value] at read
    unfold only_if at read
    split at read <;> simp_all
    split at read <;> simp_all

private theorem product {ops vs k c}
    (read : Language.traverse (Denotation.read ctx l) ops = some vs) :
    Copied q l (q.productLinks k ops) (.aggregate c k (to_values vs)) := by
  rintro (_ | ⟨⟨tag,j⟩,path⟩) ref eq
  · exact .inr (.inl ⟨_,_,_,rfl,(Option.some.inj eq).symm⟩)
  simp only [State.productLinks] at eq
  split at eq <;> try contradiction
  subst tag
  obtain ⟨op,get,link⟩ := Option.bind_eq_some_iff.mp eq
  have roundtrip : from_values (to_values vs) = vs := by
    clear read
    induction vs <;> simp_all [from_values,to_values]
  cases op with
  | constant t n =>
    cases path with
    | cons => contradiction
    | nil =>
      obtain ⟨w,im,rfl⟩ := Option.map_eq_some_iff.mp link
      obtain ⟨u,atU,ev⟩ := element read get
      cases immediate_read ev im
      exact .inr (.inr ⟨w,by simp [follow,roundtrip,atU],rfl⟩)
  | copy i =>
    refine .inl ⟨i,path,link,?_⟩
    obtain ⟨u,atU,ev⟩ := element read get
    simp only [follow,ite_true,roundtrip,atU,show l i = some u from ev]

theorem Copied.field {i : Local} {k j c fs}
    (atRoot : l i = some (.aggregate c k fs)) (get : (from_values fs)[j]? = some v) :
    Copied q l (fun path => q.links i ((k,j) :: path)) v := by
  intro path ref link
  exact .inl ⟨i,_,link,by simp [atRoot,follow,get]⟩

private theorem extracted {i k j}
    (eq : evaluate ctx l (.extract (.copy i) k j) = gives v) :
    Copied q l (fun path => q.links i ((k,j) :: path)) v := by
  cases val : l i with
  | none => simp [evaluate,Denotation.read,val,Language.bind,gives] at eq
  | some w =>
    cases w <;> simp [evaluate,Denotation.read,val,Language.bind,gives,eqb] at eq
    case aggregate c tag fs =>
      by_cases same : tag = k
      · subst tag
        cases get : (from_values fs)[j]? <;> simp [get,gives] at eq
        subst v
        exact Copied.field val get
      · simp [same] at eq

/-- The tag is a Rattle u32. The switch can read an integer of a
    different width if the intervening cast preserved its bit pattern. -/
def Tagged (l : Locals) (source : Local) (value : Option Value) :=
  ∃ c k fs v, l source = some (.aggregate c k fs) ∧ value = some v ∧
    as_bits v = some (to_bits .u32 (.pos k))

def TracksTags (q : State) (l : Locals) :=
  ∀ x i, q.links x [] = some (.discriminant i) → q.live i → Tagged l i (l x)

theorem castBits {t w v} (stable : preservesBits w t)
    (cast : Language.bind (concrete ctx t) (fun
        | .scalar ty => truncated_value ty w
        | _ => none) = some v) : as_bits v = as_bits w := by
  have step (k : IntTy) (ok : sameBits k w) (hit : truncated_value (.int k) w = some v) :
      as_bits v = as_bits w := by
    simpa [sameBits,hit] using ok
  cases t <;> try contradiction
  case int k => exact step k stable cast
  case usize =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp stable
    cases h : ctx.declarations.target.pointer_size
    · apply step .u32 a
      simpa [concrete,concrete_type,unsigned_word,h,Language.bind] using cast
    · apply step .u64 b
      simpa [concrete,concrete_type,unsigned_word,h,Language.bind] using cast
  case isize =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp stable
    cases h : ctx.declarations.target.pointer_size
    · apply step .i32 a
      simpa [concrete,concrete_type,signed_word,h,Language.bind] using cast
    · apply step .i64 b
      simpa [concrete,concrete_type,signed_word,h,Language.bind] using cast

/-- Register copies transport old links. Calls and tag observations can
    also introduce a checked equality about a new value. -/
def Produced (q : State) (l : Locals) (x : Local) (stmt : Statement) (v : Value) :=
  Copied q l (q.resultLinks stmt) v ∨ (∃ id ops, stmt = .call x (.function id []) ops) ∨
    (∃ i, q.resultLinks stmt = tagLink i ∧ (q.live i → Tagged l i (some v))) ∨
    ∃ id, stmt = .assign x (.function_pointer (.function id []))

theorem Computation.produced {D : Declarations} {F : Frame D} {imports x stmt ops params c vs}
    (op : Computation F imports q x stmt ops params c)
    (read : Language.traverse (Denotation.read (context_for F) l) ops = some vs)
    (result : ∀ rv, stmt = .assign x rv → pureOperands rv = some ops →
      evaluate (context_for F) l rv = gives v)
    (known : q.knows l) (tags : TracksTags q l) : Produced q l x stmt v := by
  cases op with
  | primitive _ links _ =>
    left
    rw [links]
    exact Copied.none
  | symbol addr =>
    cases addr with
    | table => exact .inl Copied.none
    | function id => exact .inr (.inr (.inr ⟨id,rfl⟩))
  | indirect => exact .inl Copied.none
  | invoke link _ =>
    cases link with
    | direct => exact .inr (.inl ⟨_,_,rfl⟩)
    | method => exact .inl Copied.none
  | @expression rv _ _ _ shape total =>
    have eq := result rv rfl shape
    clear result total
    cases rv <;> try exact .inl Copied.none
    case function_pointer => contradiction
    case address_of place =>
      cases place <;> try exact .inl Copied.none
      case deref src ty =>
        left
        apply operand (ctx := context_for F)
        cases h : Denotation.read (context_for F) l src with
        | none => simp [evaluate,with_place,h,Language.bind,gives] at eq
        | some value =>
          cases value <;> simp [evaluate,with_place,h,as_pointer,Language.bind,gives] at eq
          case ptr p =>
            cases res : concrete (context_for F) ty <;>
              simp [res] at eq
            rw [eq]
    case operand src =>
      left
      apply operand (ctx := context_for F)
      cases h : Denotation.read (context_for F) l src <;>
        simp [evaluate,h,gives] at eq
      rw [eq]
    case construct ty k fields =>
      cases shape
      cases h : concrete (context_for F) ty <;>
        simp [evaluate,h,read,gives] at eq
      subst v
      exact .inl (product read)
    case extract src k j =>
      cases src with
      | constant => exact .inl Copied.none
      | copy i => exact .inl (extracted eq)
    case variant_of op =>
      cases op with
      | constant => exact .inl Copied.none
      | copy i =>
        refine .inr (.inr (.inl ⟨i,rfl,fun _ => ?_⟩))
        cases val : l i with
        | none => simp [evaluate,Denotation.read,val,Language.bind,gives] at eq
        | some a =>
          cases a <;> simp [evaluate,Denotation.read,val,Language.bind,gives] at eq
          case aggregate c k fs =>
            subst v
            exact ⟨c,k,fs,_,val,rfl,rfl⟩
    case truncating_cast ty to op =>
      cases op with
      | constant => exact .inl Copied.none
      | copy y =>
        simp only [Produced,State.resultLinks,State.convertLinks]
        split <;> try exact .inl Copied.none
        rename_i i link
        split
        · rename_i ok
          refine .inr (.inr (.inl ⟨_,rfl,fun live => ?_⟩))
          obtain ⟨c,k,fs,w,val,hit,bits⟩ := tags y i link live
          rw [Option.any_eq_true] at ok
          obtain ⟨xs,opts,all⟩ := ok
          obtain ⟨_,a,mem,h⟩ := known y xs opts
          cases Option.some.inj (hit.symm.trans h)
          have same := List.all_eq_true.mp all w mem
          obtain ⟨out,get,hv⟩ := Option.bind_eq_some_iff.mp (show
            (cast_by (context_for F) l truncated_value ty to (.copy y) >>= gives) = gives v from eq)
          simp only [gives,Option.some.injEq,Trees.Node.ret.injEq] at hv
          subst out
          cases test : has_type (context_for F) w ty <;>
            simp [cast_by,read_as,Denotation.read,hit,Language.bind,only_if,test] at get
          exact ⟨c,k,fs,_,val,rfl,(castBits (ctx := context_for F) same get).trans bits⟩
        · exact .inl Copied.none

end Rust.Storage.Linear
