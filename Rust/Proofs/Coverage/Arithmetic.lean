-- Local: Prove result types for checked integer arithmetic and layout queries.
module

public import Rust.Proofs.Coverage.Results
public import Rust.Proofs.Coverage.ByteViews
public import Rust.Proofs.Compatibility.References.Bounds

@[expose] public section
namespace Rust.Coverage.Arithmetic
open Rattle Rattle.Language Rattle.Denotation Rattle.Sep.Statements Rust.References

variable {D : Declarations} {F : Frame D}

/-- Reducing magnitude without changing a nonzero sign stays within
    the signed or unsigned range, including at the signed minimum. -/
theorem reduced {k a} (ok : fits k a) (f : Nat → Nat) (bound : ∀ n, f n ≤ n) :
    fits k (match a with
      | .pos n => .pos (f n)
      | .negsuc n => Integers.negative (f (n+1))) := by
  cases a with
  | pos n =>
    have small := bound n
    cases k <;> simp [fits,min_value,max_value,width,is_signed,Integers.negative,
      Integers.leb_ℤ,Integers.positive_part,Integers.negative_part,leb] at ok ⊢ <;> omega
  | negsuc n =>
    have small := bound (n+1)
    cases eq : f (n+1) <;> cases k <;>
      simp [fits,min_value,max_value,width,is_signed,Integers.negative,eq,
        Integers.leb_ℤ,Integers.positive_part,Integers.negative_part,leb] at ok ⊢ <;> omega

/-- Both an exact value and a lower bound can certify strict division.
    The lower bound belongs to the current contents of the register. -/
def Positive (F : Frame D) (q : Storage.Linear.State) (y : Operand) (k : IntTy) :=
  ∀ l, q.Facts l → ∃ n, Denotation.read (context_for F) l y = some (.int k (.pos (n+1)))

def positive (F : Frame D) (q : Storage.Linear.State) (y : Operand) :
    Option (Σ k, PLift (Positive F q y k)) := do
  match rhs : Denotation.read (context_for F) (Results.fixed q) y with
  | some (.int k (.pos (n+1))) =>
    return ⟨k,⟨fun l facts => ⟨n,Results.fixed_read facts rhs⟩⟩⟩
  | _ =>
    match op : y with
    | .copy i =>
      match link : q.links i [] with
      | some (.lower k (n+1)) =>
        return ⟨k,⟨by
          intro l facts
          obtain ⟨v,lo,get⟩ := facts.lower _ _ _ _ link
          cases v with
          | zero => omega
          | succ w => rw [op]; exact ⟨w,get⟩⟩⟩
      | _ => none
    | _ => none

/-- The result of truncating division is representable unless the
    minimum signed value is divided by minus one. Zero is checked
    separately because it prevents evaluation of the operation. -/
theorem quotientFits {k a b} (num : fits k a) (den : fits k b)
    (apart : a ≠ min_value k ∨ b ≠ .negsuc 0) : fits k (Integers.div a b) := by
  cases b with
  | pos n =>
    have ok := reduced num (· / n) (fun i => Nat.div_le_self i _)
    cases a <;> exact ok
  | negsuc n =>
    have signed : is_signed k = true := by
      cases h : is_signed k
      · simp [fits,min_value,h,Integers.leb_ℤ,Integers.positive_part,
          Integers.negative_part,leb] at den
      · rfl
    have pos : 0 < 2 ^ (width k - 1) := Nat.pow_pos (by decide)
    obtain ⟨limit,size⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    cases a with
    | pos m =>
      have small := Nat.div_le_self m (n+1)
      cases q : m / (n+1) <;>
        simp [fits,min_value,max_value,signed,size,Integers.div,Integers.negative,q,
          Integers.leb_ℤ,Integers.positive_part,Integers.negative_part,leb] at num ⊢ <;> omega
    | negsuc m =>
      have small := Nat.div_le_self (m+1) (n+1)
      have shrink : 0 < n → (m+1) / (n+1) < m+1 :=
        fun h => Nat.div_lt_self (by omega) (by omega)
      simp [fits,min_value,max_value,signed,size,Integers.div,Integers.negative,
        Integers.leb_ℤ,Integers.positive_part,Integers.negative_part,leb] at num apart ⊢
      by_cases h : 0 < n
      · have := shrink h
        omega
      · omega

def Avoids (F : Frame D) (q : Storage.Linear.State) (x : Operand) (v : Value) :=
  ∀ l, q.Facts l → Denotation.read (context_for F) l x ≠ some v

def avoids (F : Frame D) (q : Storage.Linear.State) (x : Operand) (v : Value) :
    Option (PLift (Avoids F q x v)) := do
  match fixed : Denotation.read (context_for F) (Results.fixed q) x with
  | some w =>
    if diff : w ≠ v then
      return ⟨fun l h eq => diff (Option.some.inj ((Results.fixed_read h fixed).symm.trans eq))⟩
    else none
  | none =>
    let .copy i := x | none
    let some (.excludes vs) := q.links i [] | none
    if h : x = .copy i ∧ q.links i [] = some (.excludes vs) ∧
        Storage.Linear.ScalarValues.includes vs [v] = true then
      return ⟨by
        intro l facts
        rw [h.1]
        exact facts.excluded _ _ _ h.2.1 v (Storage.Linear.ScalarValues.includes_sound h.2.2 (.head _))⟩
    else none

/-- Both strict operations need a nonzero divisor and exclusion of
    one simultaneous pair. Either operand can rule out that pair. -/
def SafePair (F : Frame D) (q : Storage.Linear.State) (x y : Operand) (k : IntTy) :=
  ∀ l a b, q.Facts l →
    Denotation.read (context_for F) l x = some (.int k a) →
    Denotation.read (context_for F) l y = some (.int k b) →
    b ≠ .pos 0 ∧ (a ≠ min_value k ∨ b ≠ .negsuc 0)

def safePair (F : Frame D) (q : Storage.Linear.State) (x y : Operand) (k : IntTy) :
    Option (PLift (SafePair F q x y k)) := do
  if let some ⟨t,pos⟩ := positive F q y then
    if e : k = t then
      return ⟨by
        intro l a b facts _ right
        subst t
        obtain ⟨n,get⟩ := pos.down l facts
        cases Option.some.inj (right.symm.trans get)
        exact ⟨by simp,.inr (by simp)⟩⟩
  let nz ← avoids F q y (.int k (.pos 0))
  if let some neg := avoids F q y (.int k (.negsuc 0)) then
    return ⟨by
      intro l a b facts _ right
      exact ⟨fun eq => nz.down l facts (eq ▸ right),.inr fun eq => neg.down l facts (eq ▸ right)⟩⟩
  let above ← avoids F q x (.int k (min_value k))
  return ⟨by
    intro l a b facts left right
    exact ⟨fun eq => nz.down l facts (eq ▸ right),.inl fun eq => above.down l facts (eq ▸ left)⟩⟩

theorem divide {args q dst op ty x y k}
    (which : op = BinaryOp.div .strict ∨ op = BinaryOp.rem .strict)
    (t : concrete (context_for F) ty = some (.scalar (.int k)))
    (safe : SafePair F q x y k) :
    Storage.Linear.Computation F args q dst (.assign dst (.binary op ty x y)) [x,y]
      [.scalar (.int k),.scalar (.int k)] (.scalar (.int k)) := by
  refine .expression rfl ?_
  intro l vs facts reads types
  cases types with
  | cons first rest =>
    cases rest with
    | cons second done =>
      cases done
      obtain ⟨a,rfl⟩ := integer_input first
      obtain ⟨b,rfl⟩ := integer_input second
      cases hx : Denotation.read (context_for F) l x <;>
        cases hy : Denotation.read (context_for F) l y <;>
        simp [Language.traverse,hx,hy,Language.bind] at reads
      obtain ⟨rfl,rfl⟩ := reads
      obtain ⟨nonzero,apart⟩ := safe l a b facts hx hy
      have nz : Integers.eqb_ℤ b (.pos 0) = false := by
        cases b with
        | pos n => cases n <;> first | rfl | exact (nonzero rfl).elim
        | negsuc n => rfl
      have eq : eqb_IntTy k k = true := by cases k <;> rfl
      have quot := quotientFits (integer_typed_iff.mp first) (integer_typed_iff.mp second) apart
      have rem : fits k (Integers.rem a b) := by
        have ok := reduced (integer_typed_iff.mp first) (· % Integers.magnitude b) (fun i => Nat.mod_le i _)
        cases a <;> exact ok
      rcases which with rfl | rfl
      · refine ⟨_,integer_typed_iff.mpr quot,?_⟩
        simp [evaluate,read_as,hx,hy,(has_type_iff t).mpr first,only_if,Language.bind,
          binary_value,eq,int_binary,quotient,nz,int_result,Language.exact,quot,binary_mode,gives_in,gives]
      · refine ⟨_,integer_typed_iff.mpr rem,?_⟩
        simp [evaluate,read_as,hx,hy,(has_type_iff t).mpr first,only_if,Language.bind,
          binary_value,eq,int_binary,quotient,nz,int_result,Language.exact,quot,binary_mode,gives_in,gives]

def overflowing : WideOp → Bool
  | .overflowing_add | .overflowing_sub | .overflowing_mul => true
  | _ => false

/-- The evaluator returns a wrapped integer and an overflow flag, even
    when the mathematical result does not fit into the source type. -/
theorem wide {c k ty x y op} (ctor : Constructor D c 0)
    (shape : ctor.params = [.scalar (.int k),.scalar .bool])
    (resolved : concrete (context_for F) ty = some c)
    (pair : as_struct (context_for F) c = some c)
    (ok : overflowing op) :
    TotalExpression F (.intrinsic (.wide op ty) [x,y]) [x,y]
      [.scalar (.int k),.scalar (.int k)] c := by
  intro l vs read types
  cases types with
  | cons first rest =>
    cases rest with
    | cons second done =>
      cases done
      obtain ⟨a,rfl⟩ := integer_input first
      obtain ⟨b,rfl⟩ := integer_input second
      have eq : eqb_IntTy k k = true := by cases k <;> rfl
      have result : ∃ z, wide_values op [.int k a,.int k b] =
          some [.int k (wrap k z),.bool (!fits k z)] := by
        cases op <;> first | contradiction | (simp only [wide_values,as_integer,eq,only_if,
          Language.bind,int_wide,carry_in,with_overflow]; exact ⟨_,rfl⟩)
      obtain ⟨z,out⟩ := result
      refine ⟨_,ctor.build [.int k (wrap k z),.bool (!fits k z)] ?_,?_⟩
      · rw [shape]
        exact .cons (wrap_typed _ _) (.cons ⟨rfl,_,rfl⟩ .nil)
      · simp [evaluate,read,has_intrinsic,intrinsic_action,resolved,Language.bind,pair,out]

theorem word {rv n} (valid : fits (unsigned_word D.target) (.pos n))
    (eval : ∀ l, evaluate (context_for F) l rv = gives (usize_value (context_for F) n)) :
    TotalExpression F rv [] [] (.scalar (.int (unsigned_word D.target))) := by
  intro l _ _ _
  refine ⟨_,⟨rfl,?_⟩,eval l⟩
  let k := unsigned_word D.target
  have eq : eqb_IntTy k k = true := by cases k <;> rfl
  refine ⟨number_bytes D.target.endianness (width k / 8)
    (to_bits k (.pos n)) .no_provenance,?_⟩
  change only_if (eqb_IntTy k k && fits k (.pos n)) _ = _
  rw [eq,valid]
  rfl

def layoutQuery (frame : Frame D) (t : Ty) (alignment : Bool) :
    Option (Expression frame (if alignment then .align_of t else .size_of t)) :=
  match h : concrete (context_for frame) t with
  | none => none
  | some c =>
    match e : layout_of D c with
    | none => none
    | some l =>
      if valid : fits (unsigned_word D.target) (.pos (if alignment then l.align else l.size)) then
        some ⟨[],[],_,by cases alignment <;> rfl,word valid (fun _ => by
          cases alignment <;> simp only [Bool.false_eq_true,↓reduceIte,evaluate,h,Language.bind,with_layout]
            <;> simp [context_for,e])⟩
      else none

-- Extracting an address reads only the pointer bits. It grants no
-- access to the pointed-to storage and carries no provenance forward.
theorem addressBits {op} :
    TotalExpression F (.intrinsic .addr [op]) [op] [.scalar .raw_pointer]
      (.scalar (.int (unsigned_word D.target))) := by
  intro l vs reads types
  cases types with
  | @cons _ v _ _ input rest =>
    cases rest
    obtain ⟨_,bytes,enc⟩ := input
    cases v <;> try contradiction
    case ptr p =>
      change only_if (leb 0 p.address && ltb p.address (address_space D.target)) _ = some _ at enc
      have bound : p.address < address_space D.target := by
        cases top : ltb p.address (address_space D.target) with
        | false => simp [top,only_if] at enc
        | true => simpa [ltb,Nat.blt_eq] using top
      refine ⟨_,word_typed (F := F) bound,?_⟩
      rw [evaluate,reads]
      rfl

/-- Rattle's raw offset primitive reduces the address modulo the target
    address space. A live allocation is required separately for any
    access, and nonzero results need their own bounds proof. -/
theorem rawOffset {a d} :
    TotalExpression F (.intrinsic .offset [a,d]) [a,d]
      [.scalar .raw_pointer,.scalar (.int (signed_word D.target))] (.scalar .raw_pointer) := by
  intro l vs read types
  cases types with
  | @cons _ v _ _ first rest =>
    cases rest with
    | cons second done =>
      cases done
      obtain ⟨n,rfl⟩ := integer_input second
      obtain ⟨_,_,enc⟩ := first
      cases v <;> try contradiction
      case ptr p =>
        let r := moved_by (context_for F) p n
        have top : 0 < address_space D.target := Nat.pow_pos (by decide)
        have limit : r.address < address_space D.target := by
          change Integers.modulo _ (address_space D.target) < _
          cases Integers.add (.pos p.address) n
          · exact Nat.mod_lt _ top
          · exact Nat.sub_lt top (Nat.succ_pos _)
        refine ⟨.ptr r,⟨rfl,number_bytes D.target.endianness (word_bytes D.target) r.address r.provenance,?_⟩,?_⟩
        · change only_if (leb 0 r.address && ltb r.address (address_space D.target)) _ = some _
          simp [only_if,leb,ltb,limit]
        · rw [evaluate,read]
          change intrinsic_action (context_for F) .offset [.ptr p,.int (signed_word D.target) n] = _
          simp only [intrinsic_action]
          change cond (eqb_IntTy (signed_word D.target) (signed_word D.target)) _ _ = _
          unfold signed_word
          split <;> rfl

def check (frame : Frame D) : (rv : Rvalue) → Option (Expression frame rv)
  | .intrinsic .offset [a,d] => some ⟨_,_,_,rfl,rawOffset⟩
  | .intrinsic (.transmute a b) [x] =>
    Transmutation.check frame a b x <|> ByteViews.check frame a b x
  | .intrinsic .addr [x] => some ⟨[x],_,_,rfl,addressBits⟩
  | .intrinsic (.wide op ty) [x,y] => do
    match h : concrete (context_for frame) ty with
    | none => none
    | some c =>
      let ctor ← constructorFor D c 0
      match g : ctor.params with
      | [.scalar (.int k),.scalar .bool] =>
        if ok : as_struct (context_for frame) c = some c ∧ overflowing op = true then
          return ⟨_,_,_,rfl,wide ctor g h ok.1 ok.2⟩
        else none
      | _ => none
  | .const_value j =>
    match h : Language.bind (lookup (context_for frame).environment j) as_const with
    | some n =>
      if valid : fits (unsigned_word D.target) (.pos n) then
        some ⟨[],[],_,rfl,word valid (fun _ => by rw [evaluate,h]; rfl)⟩
      else none
    | _ => none
  | .size_of t => layoutQuery frame t false
  | .align_of t => layoutQuery frame t true
  | _ => none

end Rust.Coverage.Arithmetic
