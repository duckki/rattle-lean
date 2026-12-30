-- Local: Read a Rust stack field from its enclosing Rattle allocation and restore the frame.
module

public import Rust.Proofs.Compatibility.Storage.Homes
public import Rust.Proofs.Typing.Storage.Homes
public import Rust.Proofs.Typing.Storage.Origins

@[expose] public section
namespace Rust.Storage

open Rattle Rattle.Language Rattle.Assertions Rattle.Denotation Rattle.Triples
open Rattle.Triples.State Rattle.Sep.Statements Rust.References Rust.Transfers Rust.Proofs
open Rust.Borrow.Places

variable {D : Declarations} {parent c : Concrete} {src o : Origin} {off : Nat}

/-- Nested selections compose without a second copy of the parent's bytes. -/
theorem PartOf.trans {next : Concrete} {t : Origin} {d : Nat}
    (outer : PartOf D parent src off c o) (inner : PartOf D c o d next t)
    : PartOf D parent src (off + d) next t := by
  constructor
  · have := outer.fits
    have := inner.fits
    omega
  · intro a h
    rw [← Nat.add_assoc]
    exact inner.aligned _ (outer.aligned _ h)
  · intro base xs valid
    have h := inner.decode _ _ (outer.decode base xs valid)
    rw [show from_offset (off + d) xs = from_offset d (from_offset off xs) by
      funext i; simp [from_offset,Nat.add_assoc]]
    exact h

theorem bytes_part (C : Type) (q : Ownership.Share) (p : Pointer) (xs : Bytes)
    {n size : Nat} (fits : off + n ≤ size)
    : ∃ rest,
        bytes_at C q p size xs
        = bytes_at C q (offset_by p off) n (from_offset off xs) ∗ rest := by
  let k := size - (off + n)
  have total : size = off + (n + k) := by unfold k; omega
  rw [total,bytes_append,bytes_append C _ _ n k]
  exact ⟨_,by rw [← sep_assoc,sep_comm (bytes_at C q p off xs),sep_assoc]⟩

variable {C : Type} {F : Frame D} {L : Logic (space C)} {claim : Claim} {m : RunClaims}
  {homes : Homes} {base : Local → Pointer} {slots : Slots C} {l : Locals}
  {sources : Sources} {init : Local → Bool} {i x : Local} {place : Place} {path : Path}

theorem Selection.base_origin {a : Local} {ty : Ty}
    (sel : Selection F homes sources i (.deref (.copy a) ty) path c o)
    : sources i = o := by
  cases sel
  rfl

theorem PartOf.refl {ty : Concrete} {src : Origin} : PartOf D ty src 0 ty src := by
  constructor
  · simp
  · intro a ha; simpa using ha
  · intro base xs valid
    rwa [show from_offset 0 xs = xs by funext i; simp [from_offset]]

theorem ExactPart.refl {ty : Concrete} : ExactPart D ty 0 ty [] :=
  fun v ty => ⟨v,ty,fun _ => rfl,PartOf.refl⟩

theorem ExactPart.tagged {p : Linear.Trail} {k : Nat}
    (exactPart : ExactPart D parent off c p) (part : PartOf D parent .value off c .value) :
    PartOf D parent (.tagged p k) off c (.selected k) := by
  refine ⟨part.fits,part.aligned,?_⟩
  rintro base xs ⟨v,decoded,typed,prior⟩
  obtain ⟨w,hw,eq,cell⟩ := exactPart v typed
  obtain ⟨u,read,_,same⟩ := cell.decode base xs ⟨v,decoded,typed,rfl⟩
  change u = w at same
  subst u
  refine ⟨w,read,hw,Origin.tagged_iff.mpr ((hasTag_iff (v := w) (k := k) (path := [])).mpr ?_)⟩
  have here := eq []
  rw [List.append_nil] at here
  rw [← here]
  exact (hasTag_iff (v := v) (k := k) (path := p)).mp (Origin.tagged_iff.mp prior)

theorem ExactPart.trans {next : Concrete} {d : Nat} {p q : Linear.Trail}
    (outer : ExactPart D parent off c p) (inner : ExactPart D c d next q) :
    ExactPart D parent (off + d) next (p ++ q) := by
  intro v typed
  obtain ⟨w,hw,eq,first⟩ := outer v typed
  obtain ⟨y,hy,same,last⟩ := inner w hw
  exact ⟨y,hy,fun path => by rw [List.append_assoc,eq,same],first.trans last⟩

/-- Restrict a saved observation to a field of the selected variant.
    The observation must name the same trail of the original value. -/
theorem ExactPartFrom.selected {p : Linear.Trail} {k : Nat}
    (precise : ExactPartFrom D parent src off c p)
    (part : PartOf D parent src off c .value)
    (active : (p,k) ∈ src.observations) :
    PartOf D parent src off c (.selected k) := by
  refine ⟨part.fits,part.aligned,?_⟩
  rintro base xs ⟨v,read,typed,valid⟩
  obtain ⟨w,hw,same,cell⟩ := precise base v typed valid
  obtain ⟨u,dec,_,eq⟩ := cell.decode base xs ⟨v,read,typed,rfl⟩
  change u = w at eq
  subst u
  have atRoot := same []
  rw [List.append_nil] at atRoot
  refine ⟨w,dec,hw,Origin.tagged_iff.mpr (hasTag_iff.mpr ?_)⟩
  rw [← atRoot]
  exact (hasTag_iff (path := p)).mp (Origin.observed valid (p,k) active)

theorem ExactPartFrom.trans {next : Concrete} {d : Nat} {p q : Linear.Trail}
    (outer : ExactPartFrom D parent src off c p) (inner : ExactPart D c d next q) :
    ExactPartFrom D parent src (off + d) next (p ++ q) := by
  intro base v typed valid
  obtain ⟨w,hw,eq,first⟩ := outer base v typed valid
  obtain ⟨y,hy,same,last⟩ := inner w hw
  exact ⟨y,hy,fun path => by rw [List.append_assoc,eq,same],first.trans last⟩

theorem ExactPartFrom.payload {next : Concrete} {d k : Nat} {p q : Linear.Trail}
    (outer : ExactPartFrom D parent src off c p)
    (active : (p,k) ∈ src.observations)
    (inner : ExactPartFrom D c (.selected k) d next q) :
    ExactPartFrom D parent src (off + d) next (p ++ q) := by
  intro base v typed valid
  obtain ⟨w,hw,eq,first⟩ := outer base v typed valid
  have seen : HasTag w k [] := by
    have atRoot := eq []
    rw [List.append_nil] at atRoot
    apply hasTag_iff.mpr
    rw [← atRoot]
    exact (hasTag_iff (path := p)).mp (Origin.observed valid (p,k) active)
  obtain ⟨y,hy,same,last⟩ := inner base w hw (Origin.tagged_iff.mpr seen)
  exact ⟨y,hy,fun path => by rw [List.append_assoc,eq,same],first.trans last⟩

/-- Borrow a byte interval of a protected product at the existing share.
    Returning exactly those bytes restores the original referent, including
    all sibling fields and the parent's decoding evidence. -/
theorem PartOf.exposeWith {p : Pointer} {cap : Bool} {rest : Pred C}
    {accept valid : Value → Prop}
    (select : ∀ v, accept v → ∃ src o, PartOf D parent src off c o ∧
      HoldsValue D (fun _ => p) src parent v ∧
      ∀ w, HoldsValue D (fun _ => p) o c w → valid w) :
    Read.Exposes D c valid (offset_by p off)
      (ReferentAs C D parent accept cap (.ptr p) ∗ rest) := by
  rintro view bank ⟨left,right,join,⟨p',q,bytes,⟨same,aligned,decoded⟩,owns⟩,carried⟩
  cases same
  obtain ⟨v,read,ty⟩ := decoded
  obtain ⟨src,o,part,start,finish⟩ := select v ty
  let share := if cap then Ownership.Share.whole else q
  obtain ⟨other,split⟩ := bytes_part C share p bytes part.fits
  have raw : (bytes_at C share p (layout_for D parent).size bytes ∗ rest).holds view bank :=
    ⟨left,right,join,owns,carried⟩
  rw [split,sep_assoc] at raw
  refine ⟨share,from_offset off bytes,other ∗ rest,part.aligned _ aligned,?_,raw,?_⟩
  · obtain ⟨w,atField,ok⟩ := part.decode (fun _ => p) bytes ⟨v,read,start⟩
    exact ⟨w,atField,finish _ ok⟩
  · rw [← sep_assoc,← split]
    rintro u r ⟨x,y,h,hx,hy⟩
    exact ⟨x,y,h,⟨p,q,bytes,⟨rfl,aligned,v,read,ty⟩,hx⟩,hy⟩

theorem PartOf.exposeAs {p : Pointer} {cap : Bool} {rest : Pred C}
    {accept valid : Value → Prop} (part : PartOf D parent src off c o)
    (start : ∀ base v, accept v → HoldsValue D base src parent v)
    (finish : ∀ base v, HoldsValue D base o c v → valid v) :
    let P := ReferentAs C D parent accept cap (.ptr p) ∗ rest
    ∀ view r, P.holds view r → ∃ q bytes, ∃ carry : Pred C,
      (offset_by p off).address % (layout_for D c).align = 0 ∧ DecodesAs D c valid bytes ∧
      (bytes_at C q (offset_by p off) (layout_for D c).size bytes ∗ carry).holds view r ∧
      Entails (bytes_at C q (offset_by p off) (layout_for D c).size bytes ∗ carry) P := by
  exact PartOf.exposeWith fun _ h => ⟨src,o,part,start _ _ h,finish _⟩

theorem PartOf.expose {p : Pointer} {cap : Bool} {rest : Pred C}
    (part : PartOf D parent .value off c .value) :
    let P := Referent C D parent cap (.ptr p) ∗ rest
    ∀ view r, P.holds view r → ∃ q bytes, ∃ carry : Pred C,
      (offset_by p off).address % (layout_for D c).align = 0 ∧ Decodes D c bytes ∧
      (bytes_at C q (offset_by p off) (layout_for D c).size bytes ∗ carry).holds view r ∧
      Entails (bytes_at C q (offset_by p off) (layout_for D c).size bytes ∗ carry) P :=
  part.exposeAs (fun _ _ h => ⟨h,trivial⟩) (fun _ _ h => h.1)

/-- A load can temporarily separate the requested byte interval. Keeping
    the very same bytes allows reassembly of every enclosing product. -/
theorem StackPart.readInto {target : Concrete} {a : Local} (part : StackPart D parent (sources i) off c o)
    (mem : (i,a,parent) ∈ homes)
    (atPlace : ∀ p, l a = some (.ptr p) → Located F l place (offset_by p off) c)
    (machine : L.machine_state = machine_state C m)
    (inv : Installed D base homes slots l) (ready : init i = true)
    (layout : HasLayout D c) (dest : local_type F x = some target)
    (valid : ∀ v, HoldsValue D base o c v → HasType D target v)
    : Triple L claim (slots sources init)
        (run_statement (context_for F) F.locals (.assign x (.load place)) l)
        (fun r =>
          given (∃ v, HoldsValue D base o c v ∧ r = .normally (Denotation.update l x v))
            (slots sources init)) := by
  obtain ⟨p,addr,_,home⟩ := inv _ _ _ mem
  obtain ⟨rest,eq,_⟩ := home sources init
  rw [eq,ready]
  apply (Read.load_into (accept := HoldsValue D base o c) valid
    machine (atPlace p addr) layout dest ?_).sound
  rintro view bank ⟨left,right,join,⟨bytes,⟨aligned,wf,decoded⟩,owns⟩,carried⟩
  obtain ⟨other,split⟩ := bytes_part C .whole p bytes part.fits
  have raw : (bytes_at C .whole p (layout_for D parent).size bytes ∗ rest).holds view bank :=
    ⟨left,right,join,owns,carried⟩
  rw [split,sep_assoc] at raw
  refine ⟨.whole,from_offset off bytes,other ∗ rest,part.aligned _ aligned,
    part.decode _ _ wf decoded,raw,?_⟩
  rw [← sep_assoc,← split]
  rintro u r ⟨x,y,h,hx,hy⟩
  exact ⟨x,y,h,⟨bytes,⟨aligned,wf,decoded⟩,hx⟩,hy⟩

theorem StackPart.read {a : Local} (part : StackPart D parent (sources i) off c o)
    (mem : (i,a,parent) ∈ homes)
    (atPlace : ∀ p, l a = some (.ptr p) → Located F l place (offset_by p off) c)
    (machine : L.machine_state = machine_state C m)
    (inv : Installed D base homes slots l) (ready : init i = true)
    (layout : HasLayout D c) (dest : local_type F x = some c)
    : Triple L claim (slots sources init)
        (run_statement (context_for F) F.locals (.assign x (.load place)) l)
        (fun r =>
          given (∃ v, HoldsValue D base o c v ∧ r = .normally (Denotation.update l x v))
            (slots sources init)) :=
  part.readInto mem atPlace machine inv ready layout dest (fun _ h => h.1)

theorem Selection.read (sel : Selection F homes sources i place path c o)
    (machine : L.machine_state = machine_state C m)
    (inv : Installed D base homes slots l) (ready : init i = true)
    (layout : HasLayout D c) (dest : local_type F x = some c)
    : Triple L claim (slots sources init)
        (run_statement (context_for F) F.locals (.assign x (.load place)) l)
        (fun r =>
          given (∃ v, HoldsValue D base o c v ∧ r = .normally (Denotation.update l x v))
            (slots sources init)) := by
  cases sel with
  | whole mem typeOf =>
      obtain ⟨_,addr,_,home⟩ := inv _ _ _ mem
      exact read_home machine ready home ((Projection.base typeOf).locate addr) layout dest
  | @field a parent place path off c o n mem proj part =>
      exact part.stack.read mem (fun _ h => proj.locate h) machine inv ready layout dest

end Rust.Storage
