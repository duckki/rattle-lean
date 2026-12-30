-- Local: Prove totality of Rattle scalar operations for all input values.
module

public import Rust.Proofs.Coverage.Registers
public import Rust.Proofs.Coverage.Variants
public import Rattle.Logic.Sep.Statements.Symbolic

@[expose] public section
namespace Rust.Coverage
open Rattle Rattle.Language Rattle.Denotation Rattle.Sep.Statements
open Rust.References Rust.Borrow.Places Rust.Borrow.Flow

variable {D : Declarations} {F : Frame D} {f : Language.Function}

theorem integer_input {v k} (ty : HasType D (.scalar (.int k)) v) :
    ∃ z, v = .int k z := by
  obtain ⟨_,bytes,enc⟩ := ty
  cases v <;> try contradiction
  case int own z =>
    change only_if (eqb_IntTy own k && fits k z) _ = some bytes at enc
    have eq : eqb_IntTy own k = true := by
      cases h : eqb_IntTy own k <;> simp [h,only_if] at enc ⊢
    obtain rfl : own = k := by cases k <;> cases own <;> first | rfl | contradiction
    exact ⟨z,rfl⟩

theorem bits_bound (k : IntTy) (z : Integers.ℤ) : to_bits k z < 2 ^ width k := by
  have pos : 0 < 2 ^ width k := Nat.pow_pos (by decide)
  cases z with
  | pos n => exact Nat.mod_lt _ pos
  | negsuc n =>
    change 2 ^ width k - (n % 2 ^ width k + 1) < _
    omega

theorem bits_typed (k : IntTy) (n : Nat) (bound : n < 2 ^ width k) :
    HasType D (.scalar (.int k)) (.int k (from_bits k n)) := by
  have fit : fits k (from_bits k n) = true := by
    rw [from_bits]
    cases h : fits k (.pos n) with
    | true => exact h
    | false =>
      have eq : Integers.difference n (2 ^ width k) =
          .negsuc (2 ^ width k - (n+1)) := by
        simp [Integers.difference,leb,Nat.not_le.mpr bound]
      simp only [Bool.cond_false,eq]
      cases k <;> simp [fits,min_value,max_value,width,is_signed,Integers.negative,
        Integers.leb_ℤ,Integers.positive_part,Integers.negative_part,leb] at h bound ⊢ <;>
        rw [← Bool.not_eq_true,Nat.ble_eq] at h <;> omega
  have eq : eqb_IntTy k k = true := by cases k <;> rfl
  refine ⟨rfl,number_bytes D.target.endianness (width k / 8)
    (to_bits k (from_bits k n)) .no_provenance,?_⟩
  change only_if (eqb_IntTy k k && fits k (from_bits k n)) _ = _
  rw [eq,fit]
  rfl

theorem wrap_typed (k : IntTy) (z : Integers.ℤ) :
    HasType D (.scalar (.int k)) (.int k (wrap k z)) := by
  exact bits_typed k _ (bits_bound k z)

def integerOp : BinaryOp → Bool
  | .add .wrapping | .sub .wrapping | .mul .wrapping
  | .bit_and | .bit_or | .bit_xor | .bit_nand => true
  | _ => false

def compareOp : BinaryOp → Bool
  | .eq | .ne | .lt | .le | .gt | .ge => true
  | _ => false

/-- The annotation of a binary operation describes the left operand.
    The right operand can have a different width, in particular for shifts. -/
theorem binary_values {op ty x y a b c}
    (t : concrete (context_for F) ty = some a)
    (rule : ∀ u v, HasType D a u → HasType D b v → ∃ w, HasType D c w ∧
      (binary_value op u v >>= gives_in (binary_mode op)) = gives w) :
    TotalExpression F (.binary op ty x y) [x,y] [a,b] c := by
  intro l vs reads types
  cases types with
  | cons hx rest =>
    cases rest with
    | cons hy done =>
      cases done
      cases ex : Denotation.read (context_for F) l x <;>
        cases ey : Denotation.read (context_for F) l y <;>
        simp [Language.traverse,ex,ey,Language.bind] at reads
      obtain ⟨rfl,rfl⟩ := reads
      obtain ⟨w,typed,val⟩ := rule _ _ hx hy
      exact ⟨w,typed,by simpa [evaluate,read_as,ex,ey,Language.bind,(has_type_iff t).mpr hx,only_if] using val⟩

/-- Pointer comparisons inspect addresses only. They neither read
    through a pointer nor require its backing cell to be available. -/
theorem pointer_compare {op ty x y c} (cmp : compareOp op)
    (t : concrete (context_for F) ty = some c)
    (kind : c = .scalar .raw_pointer ∨ c = .scalar .non_null) :
    TotalExpression F (.binary op ty x y) [x,y] [c,c] (.scalar .bool) := by
  apply binary_values t
  have ptr : ∀ v, HasType D c v → ∃ p, v = .ptr p := by
    rintro v ⟨_,_,enc⟩
    rcases kind with rfl | rfl <;> cases v <;> first | contradiction | exact ⟨_,rfl⟩
  intro u v hu hv
  obtain ⟨p,rfl⟩ := ptr u hu
  obtain ⟨r,rfl⟩ := ptr v hv
  cases op <;> first | contradiction | exact ⟨_,⟨rfl,_,rfl⟩,rfl⟩

theorem float_input {v fmt} (ty : HasType D (.scalar (.float fmt)) v) :
    ∃ bits, v = .float fmt bits := by
  obtain ⟨_,_,enc⟩ := ty
  cases v <;> try contradiction
  case float own bits =>
    have same : own = fmt := by
      cases own <;> cases fmt <;> first | rfl | contradiction
    exact ⟨bits,by rw [same]⟩

/-- Both floating operands have the same format. Comparisons use
    Rattle's IEEE operation, including unordered inputs. -/
theorem float_compare {op ty x y fmt} (cmp : compareOp op)
    (t : concrete (context_for F) ty = some (.scalar (.float fmt))) :
    TotalExpression F (.binary op ty x y) [x,y] [.scalar (.float fmt),.scalar (.float fmt)]
      (.scalar .bool) := by
  apply binary_values t
  intro u v hu hv
  obtain ⟨p,rfl⟩ := float_input hu
  obtain ⟨r,rfl⟩ := float_input hv
  have eq : eqb_Format fmt fmt = true := by cases fmt <;> rfl
  cases op <;> try contradiction
  all_goals
    simp only [binary_value,as_float,Language.bind,common_type,eq,only_if,
      float_binary,binary_mode,gives_in]
    exact ⟨_,⟨rfl,_,rfl⟩,rfl⟩

def booleanOp (op : BinaryOp) := (bool_binary op false false).isSome

theorem boolean_total {op ty x y} (ok : booleanOp op)
    (t : concrete (context_for F) ty = some (.scalar .bool)) :
    TotalExpression F (.binary op ty x y) [x,y] [.scalar .bool,.scalar .bool] (.scalar .bool) := by
  apply binary_values t
  rintro u v ⟨_,_,hu⟩ ⟨_,_,hv⟩
  cases u <;> try contradiction
  cases v <;> try contradiction
  cases op <;> first | contradiction | exact ⟨_,⟨rfl,_,rfl⟩,rfl⟩

theorem integer_typed_iff {k a} :
    HasType D (.scalar (.int k)) (.int k a) ↔ fits k a = true := by
  have eq : eqb_IntTy k k = true := by cases k <;> rfl
  constructor
  · rintro ⟨_,_,h⟩
    change only_if (eqb_IntTy k k && fits k a) _ = _ at h
    cases ok : fits k a <;> simp [only_if,eq,ok] at h ⊢
  · intro ok
    refine ⟨rfl,number_bytes D.target.endianness (width k / 8) (to_bits k a) .no_provenance,?_⟩
    change only_if (eqb_IntTy k k && fits k a) _ = _
    rw [ok,eq]
    rfl

theorem fits_floor_div {k a} (ok : fits k a) (n : Nat) :
    fits k (Integers.floor_div a n) := by
  cases a with
  | pos m | negsuc m =>
    have le := Nat.div_le_self m n
    cases k <;> simp [fits,Integers.floor_div,min_value,max_value,width,is_signed,
      Integers.negative,Integers.leb_ℤ,Integers.positive_part,Integers.negative_part,leb] at ok ⊢ <;> omega

def wrappingShift : BinaryOp → Bool
  | .shl .wrapping | .shr .wrapping => true
  | _ => false

theorem shift_total {op ty k j x y} (ok : wrappingShift op)
    (t : concrete (context_for F) ty = some (.scalar (.int k))) :
    TotalExpression F (.binary op ty x y) [x,y] [.scalar (.int k),.scalar (.int j)]
      (.scalar (.int k)) := by
  apply binary_values t
  intro u v first second
  obtain ⟨a,rfl⟩ := integer_input first
  obtain ⟨b,rfl⟩ := integer_input second
  unfold wrappingShift at ok
  split at ok <;> try contradiction
  · exact ⟨_,wrap_typed _ _,rfl⟩
  · exact ⟨_,integer_typed_iff.mpr (fits_floor_div (integer_typed_iff.mp first) _),rfl⟩

/-- Both complement and conversion to an integer are total on these
    two scalar families. No assumption on an unknown representation
    can establish that its value is integral. -/
def integralOperand (c : Concrete) :
    Option (PLift (c = .scalar .bool ∨ ∃ k, c = .scalar (.int k))) :=
  match c with
  | .scalar .bool => some ⟨.inl rfl⟩
  | .scalar (.int k) => some ⟨.inr ⟨k,rfl⟩⟩
  | _ => none

theorem complement_total {ty x c}
    (t : concrete (context_for F) ty = some c)
    (ok : c = .scalar .bool ∨ ∃ k, c = .scalar (.int k)) :
    TotalExpression F (.unary .not ty x) [x] [c] c := by
  intro l vs read types
  cases types with
  | cons hx tail =>
    cases tail
    cases ex : Denotation.read (context_for F) l x <;>
      simp [Language.traverse,ex,Language.bind] at read
    subst_vars
    simp [evaluate,read_as,ex,Language.bind,(has_type_iff t).mpr hx,only_if]
    rcases ok with rfl | ⟨k,rfl⟩
    · rename_i v
      obtain ⟨_,_,enc⟩ := hx
      cases v <;> first | contradiction | exact ⟨_,⟨rfl,_,rfl⟩,rfl⟩
    · obtain ⟨a,rfl⟩ := integer_input hx
      exact ⟨_,bits_typed k (2^width k - 1 - to_bits k a)
        (by have : 0 < 2^width k := Nat.pow_pos (by decide); omega),rfl⟩

theorem binary_total {op ty k x y} (supported : (compareOp op || integerOp op) = true)
    (t : concrete (context_for F) ty = some (.scalar (.int k))) :
    TotalExpression F (.binary op ty x y) [x,y] [.scalar (.int k),.scalar (.int k)]
      (if compareOp op then .scalar .bool else .scalar (.int k)) := by
  apply binary_values t
  intro u v hx hy
  obtain ⟨a,rfl⟩ := integer_input hx
  obtain ⟨b,rfl⟩ := integer_input hy
  have eq : eqb_IntTy k k = true := by cases k <;> rfl
  cases cmp : compareOp op with
  | true =>
    cases op <;> try contradiction
    all_goals
      simp [binary_value,eq,int_binary,comparison,binary_mode,gives_in]
      exact ⟨_,⟨rfl,_,rfl⟩,rfl⟩
  | false =>
    have supportedOp : integerOp op := by simpa [cmp] using supported
    unfold integerOp at supportedOp
    split at supportedOp <;> try contradiction
    all_goals
      simp [binary_value,eq,int_binary,int_result,binary_mode,gives_in]
      first
      | exact ⟨_,wrap_typed _ _,rfl⟩
      | exact ⟨_,bits_typed _ _ (Nat.and_lt_two_pow _ (bits_bound k b)),rfl⟩
      | exact ⟨_,bits_typed _ _ (Nat.or_lt_two_pow (bits_bound k a) (bits_bound k b)),rfl⟩
      | exact ⟨_,bits_typed _ _ (Nat.xor_lt_two_pow (bits_bound k a) (bits_bound k b)),rfl⟩
      | exact ⟨_,bits_typed k (2^width k - 1 - Nat.land (to_bits k a) (to_bits k b))
          (by have : 0 < 2^width k := Nat.pow_pos (by decide); omega),rfl⟩

/-- Factor out the operand read, the source annotation check and
    resolution of the target type for scalar conversions. -/
theorem cast_values {ty to x rv c d} (convert : Ty → Value → Option Value)
    (shape : ∀ l, evaluate (context_for F) l rv =
      (cast_by (context_for F) l convert ty to x >>= gives))
    (t : concrete (context_for F) ty = some c)
    (dest : concrete (context_for F) to = some (.scalar d))
    (rule : ∀ v, HasType D c v → ∃ w, HasType D (.scalar d) w ∧ convert d v = some w) :
    TotalExpression F rv [x] [c] (.scalar d) := by
  intro l vs reads types
  cases types with
  | cons hx rest =>
    cases rest
    cases ex : Denotation.read (context_for F) l x <;>
      simp [Language.traverse,ex,Language.bind] at reads
    subst_vars
    obtain ⟨w,typed,val⟩ := rule _ hx
    exact ⟨w,typed,by simp [shape,cast_by,read_as,ex,Language.bind,(has_type_iff t).mpr hx,
      only_if,dest,val]⟩

theorem truncation_total {ty to c j x}
    (t : concrete (context_for F) ty = some c)
    (dest : concrete (context_for F) to = some (.scalar (.int j)))
    (ok : c = .scalar .bool ∨ ∃ k, c = .scalar (.int k)) :
    TotalExpression F (.truncating_cast ty to x) [x] [c] (.scalar (.int j)) := by
  apply cast_values truncated_value (fun _ => rfl) t dest
  intro v hx
  rcases ok with rfl | ⟨k,rfl⟩
  · obtain ⟨_,_,enc⟩ := hx
    cases v <;> try contradiction
    case bool b =>
      exact ⟨_,integer_typed_iff.mpr (show fits j (.pos (cond b 1 0)) by
        cases j <;> cases b <;> rfl),rfl⟩
  · obtain ⟨a,rfl⟩ := integer_input hx
    exact ⟨_,wrap_typed j a,rfl⟩

theorem clamp_typed (j : IntTy) (a : Integers.ℤ) :
    HasType D (.scalar (.int j)) (.int j (clamp j a)) := by
  apply integer_typed_iff.mpr
  rw [clamp]
  cases h : fits j a
  · cases Integers.ltb_ℤ a (.pos 0) <;> cases j <;>
      simp [fits,min_value,max_value,width,is_signed,Integers.negative,Integers.leb_ℤ,
        Integers.positive_part,Integers.negative_part,leb]
  · exact h

theorem saturation_total {ty to c j x}
    (t : concrete (context_for F) ty = some c)
    (dest : concrete (context_for F) to = some (.scalar (.int j)))
    (ok : (∃ k, c = .scalar (.int k)) ∨ ∃ fmt, c = .scalar (.float fmt)) :
    TotalExpression F (.saturating_cast ty to x) [x] [c] (.scalar (.int j)) := by
  apply cast_values saturated_value (fun _ => rfl) t dest
  intro v hx
  rcases ok with ⟨k,rfl⟩ | ⟨fmt,rfl⟩
  · obtain ⟨a,rfl⟩ := integer_input hx
    exact ⟨_,clamp_typed j a,rfl⟩
  · obtain ⟨bits,rfl⟩ := float_input hx
    simp only [saturated_value,as_float,Language.bind,int_result]
    exact ⟨_,clamp_typed j _,rfl⟩

structure Parsed (F : Frame D) (f : Language.Function) (cs : List Concrete)
    (ops : List Operand) (raw : List Rust.Borrow.Places.Event) where
  reads : List Rust.Borrow.Places.Event
  rest : List Rust.Borrow.Places.Event
  shape : raw = reads ++ rest
  typed : Arguments F f cs ops reads

def parse (frame : Frame D) (fn : Language.Function) :
    (cs : List Concrete) → (ops : List Operand) → (raw : List Rust.Borrow.Places.Event) →
    Option (Parsed frame fn cs ops raw)
  | [],[],raw => some ⟨[],raw,rfl,.nil⟩
  | c :: cs,.constant ty n :: ops,raw => do
    let tail ← parse frame fn cs ops raw
    if h : constantOK frame c ty n then
      return ⟨tail.reads,tail.rest,tail.shape,.cons (constantOK_sound h) tail.typed⟩
    else none
  | c :: cs,.copy i :: ops,(j,⟨[],a⟩) :: xs => do
    let tail ← parse frame fn cs ops xs
    if h : i = j ∧ (a = .copy ∨ a = .move) ∧ i < (local_types fn).length ∧
        local_type frame i = some c then
      return ⟨(j,⟨[],a⟩) :: tail.reads,tail.rest,by simp [tail.shape],by
        obtain ⟨rfl,(rfl|rfl),lt,ty⟩ := h
        · exact .cons (.register (move := false) lt ty) tail.typed
        · exact .cons (.register (move := true) lt ty) tail.typed⟩
    else none
  | _,_,_ => none

structure Expression (F : Frame D) (rv : Rvalue) where
  ops : List Operand
  types : List Concrete
  result : Concrete
  shape : pureOperands rv = some ops
  total : TotalExpression F rv ops types result

def operandTy (frame : Frame D) : Operand → Option Concrete
  | .copy i => local_type frame i
  | .constant t _ => concrete (context_for frame) t

def expression (frame : Frame D) : (rv : Rvalue) → Option (Expression frame rv)
  | .construct ty k ops => do
    match h : concrete (context_for frame) ty with
    | none => none
    | some c =>
      let ctor ← constructorFor D c k
      return ⟨ops,ctor.params,c,rfl,ctor.total h ops⟩
  | .intrinsic (.repeat ty) [op] => do
    match h : concrete (context_for frame) ty with
    | some (.array_of c n) =>
      if ok : Layouts.arrayFits D c n then
        return ⟨[op],[c],_,rfl,array_repeat ok h op⟩
      else none
    | _ => none
  | .unary .not ty _ =>
    match h : concrete (context_for frame) ty with
    | some c => do return ⟨_,_,_,rfl,complement_total h (← integralOperand c).down⟩
    | none => none
  | .binary op ty _ y =>
    match h : concrete (context_for frame) ty with
    | some (.scalar .bool) =>
      if ok : booleanOp op then some ⟨_,_,_,rfl,boolean_total ok h⟩ else none
    | some (.scalar .raw_pointer) =>
      if ok : compareOp op then some ⟨_,_,_,rfl,pointer_compare ok h (.inl rfl)⟩ else none
    | some (.scalar .non_null) =>
      if ok : compareOp op then some ⟨_,_,_,rfl,pointer_compare ok h (.inr rfl)⟩ else none
    | some (.scalar (.float _)) =>
      if ok : compareOp op then some ⟨_,_,_,rfl,float_compare ok h⟩ else none
    | some (.scalar (.int _)) =>
      if ok : wrappingShift op then do
        let some (.scalar (.int j)) := operandTy frame y | none
        return ⟨_,_,_,rfl,shift_total (j := j) ok h⟩
      else if ok : (compareOp op || integerOp op) = true then
        some ⟨_,_,_,rfl,binary_total ok h⟩
      else none
    | _ => none
  | .saturating_cast ty to _ =>
    match h : concrete (context_for frame) ty, g : concrete (context_for frame) to with
    | some (.scalar (.int _)),some (.scalar (.int _)) =>
      some ⟨_,_,_,rfl,saturation_total h g (.inl ⟨_,rfl⟩)⟩
    | some (.scalar (.float _)),some (.scalar (.int _)) =>
      some ⟨_,_,_,rfl,saturation_total h g (.inr ⟨_,rfl⟩)⟩
    | _,_ => none
  | .truncating_cast ty to _ =>
    match h : concrete (context_for frame) ty, g : concrete (context_for frame) to with
    | some c,some (.scalar (.int _)) => do
      return ⟨_,_,_,rfl,truncation_total h g (← integralOperand c).down⟩
    | _,_ => none
  | _ => none

structure Computed (F : Frame D) (f : Language.Function) (s : Source)
    (dst : Nat) (rv : Rvalue) (raw : List Rust.Borrow.Places.Event) where
  rest : List Rust.Borrow.Places.Event
  sound : ∀ {params edge starts tail},
    Operations F f s params edge starts (rest.map Sum.inl) tail →
    Operations F f s params edge starts (raw.map Sum.inl) (.seq (.assign dst rv) tail)

def compute (frame : Frame D) (fn : Language.Function) (src : Source)
    (dst : Nat) (rv : Rvalue) (raw : List Rust.Borrow.Places.Event) :
    Option (Computed frame fn src dst rv raw) := do
  let expr ← expression frame rv
  let parsed ← parse frame fn expr.types expr.ops raw
  let rest := parsed.rest.tail
  if h : parsed.rest = (dst,⟨[],.write⟩) :: rest ∧
      local_type frame dst = some expr.result ∧ src.reference dst = none then
    return ⟨rest,by
      intro params edge starts tail more
      rw [parsed.shape,h.1,List.map_append]
      exact .compute expr.shape parsed.typed expr.total h.2.1 h.2.2 more⟩
  else none

end Rust.Coverage
