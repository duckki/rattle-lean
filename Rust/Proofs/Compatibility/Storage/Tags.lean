-- Local: Read a Rattle discriminant from the tag bytes of an initialized cell.
module

public import Rust.Proofs.Compatibility.Storage.Products
public import Rust.Proofs.Compatibility.Control.Loops
public import Rust.Logic.Typing.Storage.Linear
public import Rust.Proofs.Typing.Storage.Linear

@[expose] public section
namespace Rust.Storage.Linear
open Rattle Rattle.Language Rattle.Assertions Rattle.Denotation Rattle.Triples
open Rattle.Triples.State Rattle.Sep.Statements Rust.References Rust.Transfers Rust.Proofs
open Rust.Instructions Rust.Borrow.Places

variable {D : Declarations} {F : Frame D} {s : Shape} {c : Concrete}
  {p : Pointer} {l : Locals} {place : Place}

theorem TagLayout.representation (tag : TagLayout D c s) :
    layout_for D c = aggregate_layout D.target c s := by
  simp [layout_for,tag.layout]

theorem TagLayout.aligned (tag : TagLayout D c s) (h : p.address % (layout_for D c).align = 0) :
    (offset_by p s.tag.start).address % tagAlign D s = 0 := by
  rw [tag.representation] at h
  apply Nat.mod_eq_zero_of_dvd
  exact Nat.dvd_add (Nat.dvd_trans tag.base (Nat.dvd_of_mod_eq_zero h)) tag.start

/-- A standalone tag load fills the other bytes with uninitialized data.
    Successful full decoding proves that the tag bytes select a real variant. -/
theorem TagLayout.read (tag : TagLayout D c s) {xs : Bytes} {valid}
    (decoded : DecodesAs D c valid xs) :
    ∃ k, read_variant s D.target
      (overwrite (range 0 s.tag.size) (from_offset s.tag.start xs) (fun _ => .uninit)) = some k ∧
      k < s.variants.length ∧
      DecodesAs D c (fun v => valid v ∧ ∃ fs, v = .aggregate c k fs) xs := by
  obtain ⟨v,h,hv⟩ := decoded
  have saved := h
  rw [tag.representation] at h
  let full := overwrite (range 0 s.size) xs (fun _ => .uninit)
  change decode_aggregate D.target c s full = some v at h
  rw [decode_aggregate] at h
  obtain ⟨k,read,more⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨fs,atIndex,fields⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨data,_,eq⟩ := Option.bind_eq_some_iff.mp fields
  refine ⟨k,?_,(List.getElem?_eq_some_iff.mp atIndex).choose,v,saved,hv,data,(Option.some.inj eq).symm⟩
  rw [← read]
  simp only [read_variant]
  congr 1
  apply read_number_eq
  intro i hi
  have fits := tag.fits
  rw [Write.overwritten hi,from_offset,from_offset]
  exact (Write.overwritten (xs := xs) (size := s.size) (by omega)).symm

theorem TagLayout.request (tag : TagLayout D c s) (atPlace : Located F l place p c)
    {bytes : Bytes} {k : Nat} (read : read_variant s D.target bytes = some k) :
    let rv := Rvalue.variant_at place
    Read.Responds (run_rvalue D.target rv (evaluate (context_for F) l rv))
      (.plain (.load (offset_by p s.tag.start) s.tag.size (tagAlign D s)))
      bytes (.int .u32 (.pos k)) := by
  intro rv
  let decode := fun bytes => Language.bind (read_variant s D.target bytes)
    (fun i => some (Value.int .u32 (.pos i)))
  have eval : evaluate (context_for F) l rv =
      Denotation.performs (on_memory (.load (offset_by p s.tag.start)
        s.tag.size (tagAlign D s))) decode := by
    simp only [rv,evaluate,atPlace.resolve,with_layout]
    change (match layout_of D c with | some l => _ | none => _) = _
    simp only [tag.layout]
    change (shape_of D c).bind _ = _
    rw [tag.shape,Option.bind_some,atPlace.align]
    rfl
  rw [eval]
  refine ⟨_,rfl,?_⟩
  change (or_fault (decode bytes)).raw.out.1 = _
  simp only [decode,read,Language.bind]
  rfl

variable {C : Type} {m : RunClaims} {L : Logic (space C)} {claim : Claim}
  {x : Local} {valid : Value → Prop} {carry P : Pred C}

theorem totalTag {tags : List (Option Nat)} {i other n limit : Nat}
    (len : i + tags.length ≤ limit) (fallback : other < limit) :
    ∃ k, index_of_tag n i tags (some other) = some k ∧ k < limit := by
  induction tags generalizing i with
  | nil => exact ⟨_,rfl,fallback⟩
  | cons t ts ih =>
    rw [List.length_cons] at len
    rw [index_of_tag]
    cases is_number n t
    · exact ih (i := i+1) (by omega)
    · exact ⟨i,rfl,by omega⟩

/-- Every integer and pointer decoder first reads a number from all
    the bytes of its layout, even when the pointer also has provenance. -/
theorem wordRead {t : Concrete} {bytes : Bytes} {valid : Value → Prop}
    (kind : scalarWord t) (decoded : DecodesAs D t valid bytes) :
    ∃ n, read_number D.target.endianness (layout_for D t).size
      (overwrite (range 0 (layout_for D t).size) bytes (fun _ => .uninit)) = some n := by
  obtain ⟨v,ok,_⟩ := decoded
  have consumed {r : Option Nat} {f : Nat → Option Value} (h : Language.bind r f = some v) :
      ∃ n, r = some n := by
    cases r with
    | none => contradiction
    | some n => exact ⟨n,rfl⟩
  generalize heq : (overwrite (range 0 (layout_for D t).size) bytes (fun _ => .uninit)) = actual at *
  cases t <;> try contradiction
  rename_i ty
  cases ty <;> try contradiction
  all_goals
    first
    | change (int_layout D.target _).decode actual = some v at ok
      simp only [int_layout] at ok
      exact consumed ok
    | change (pointer_layout D.target 0).decode actual = some v at ok
      simp only [pointer_layout] at ok
      exact consumed ok
    | change (pointer_layout D.target 1).decode actual = some v at ok
      simp only [pointer_layout] at ok
      exact consumed ok

/-- All tag sources use one memory request. They differ only in the
    justification for decoding and restoring the selected bytes. -/
theorem TagLayout.loadBytes {post : Flow → Pred C} (tag : TagLayout D c s)
    (machine : L.machine_state = machine_state C m)
    (atPlace : Located F l place p c) (dest : local_type F x = some (.scalar (.int .u32)))
    (split : ∀ view r, P.holds view r → ∃ q bytes k, ∃ carry : Pred C,
      (offset_by p s.tag.start).address % tagAlign D s = 0 ∧
      read_variant s D.target (overwrite (range 0 s.tag.size) bytes (fun _ => .uninit)) = some k ∧
      k < s.variants.length ∧
      (bytes_at C q (offset_by p s.tag.start) s.tag.size bytes ∗ carry).holds view r ∧
      Entails (bytes_at C q (offset_by p s.tag.start) s.tag.size bytes ∗ carry)
        (post (.normally (Denotation.update l x (.int .u32 (.pos k)))))) :
    Triple L claim P
      (run_statement (context_for F) F.locals (.assign x (.variant_at place)) l) post := by
  apply Effects.sound
  apply Effects.request (.inl (.on_world (.plain (.load (offset_by p s.tag.start)
    s.tag.size (tagAlign D s)))))
  intro view r own
  obtain ⟨q,bytes,k,rest,aligned,read,lt,raw,back⟩ := split view r own
  have step := tag.request atPlace read
  have typed := (block_number (F := F) (Nat.lt_of_lt_of_le lt tag.size)).2
  have write : (finish_with (context_for F) F.locals l x (.int .u32 (.pos k))).raw.out.1 =
      .ret (.normally (Denotation.update l x (.int .u32 (.pos k)))) := by
    simp only [finish_with, Transfers.write_ok dest typed, Language.bind]
    rfl
  obtain ⟨next,head,ret⟩ := step.bind write
  refine ⟨next,?_,trivial,?_⟩
  · rw [run_statement, show (context_for F).declarations.target = D.target from rfl]
    exact head
  apply Read.load (K := fun a => at_return post (next a)) (c := claim)
    (q := q) (xs := bytes) (F := rest) machine aligned _ view r raw
  intro u bank h
  exact ⟨_,(eq_pure ret).symm,back u bank h⟩

theorem TagLayout.loadWord {t : Concrete} (tag : TagLayout D c s)
    (word : tagWord D s t = true) (machine : L.machine_state = machine_state C m)
    (atPlace : Located F l place p c) (dest : local_type F x = some (.scalar (.int .u32)))
    (split : ∀ view r, P.holds view r → ∃ q bytes, ∃ carry : Pred C,
      (offset_by p s.tag.start).address % (layout_for D t).align = 0 ∧ DecodesAs D t valid bytes ∧
      (bytes_at C q (offset_by p s.tag.start) (layout_for D t).size bytes ∗ carry).holds view r ∧
      Entails (bytes_at C q (offset_by p s.tag.start) (layout_for D t).size bytes ∗ carry) P) :
    Triple L claim P
      (run_statement (context_for F) F.locals (.assign x (.variant_at place)) l)
      (fun flow => given (∃ k, k < s.variants.length ∧
        flow = .normally (Denotation.update l x (.int .u32 (.pos k)))) P) := by
  apply tag.loadBytes machine atPlace dest
  intro view r own
  obtain ⟨q,bytes,rest,aligned,decoded,raw,back⟩ := split view r own
  simp only [tagWord,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at word
  obtain ⟨⟨kind,size,align,len⟩,other,untagged,small⟩ := word
  obtain ⟨n,number⟩ := wordRead kind decoded
  obtain ⟨k,entry,lt⟩ := totalTag (tags := s.tags) (n := n) (i := 0) (by simpa using len) small
  rw [size] at number raw back
  rw [align] at aligned
  refine ⟨q,bytes,k,rest,aligned,?_,lt,raw,?_⟩
  · simp only [read_variant,number,Language.bind,variant_of_tag,untagged]
    exact entry
  · exact fun u bank h => ⟨⟨k,lt,rfl⟩,back u bank h⟩

theorem TagLayout.loadWith {post : Flow → Pred C} (tag : TagLayout D c s)
    (machine : L.machine_state = machine_state C m)
    (atPlace : Located F l place p c) (dest : local_type F x = some (.scalar (.int .u32)))
    (split : ∀ view r, P.holds view r → ∃ q bytes, ∃ carry : Pred C,
      p.address % (layout_for D c).align = 0 ∧ DecodesAs D c valid bytes ∧
      (bytes_at C q p (layout_for D c).size bytes ∗ carry).holds view r ∧
      ∀ k, k < s.variants.length →
        DecodesAs D c (fun v => valid v ∧ ∃ fs, v = .aggregate c k fs) bytes →
        Entails (bytes_at C q p (layout_for D c).size bytes ∗ carry)
          (post (.normally (Denotation.update l x (.int .u32 (.pos k)))))) :
    Triple L claim P
      (run_statement (context_for F) F.locals (.assign x (.variant_at place)) l) post := by
  apply tag.loadBytes machine atPlace dest
  intro view r own
  obtain ⟨q,bytes,rest,aligned,decoded,raw,back⟩ := split view r own
  obtain ⟨k,read,lt,actual⟩ := tag.read decoded
  specialize back k lt actual
  have fit : s.tag.start + s.tag.size ≤ (layout_for D c).size := by
    rw [tag.representation]; exact tag.fits
  obtain ⟨other,partition⟩ := bytes_part C q p bytes fit
  rw [partition,sep_assoc] at raw back
  exact ⟨q,from_offset s.tag.start bytes,k,other ∗ rest,tag.aligned aligned,read,lt,raw,back⟩

theorem TagLayout.loadFrom (tag : TagLayout D c s)
    (machine : L.machine_state = machine_state C m)
    (atPlace : Located F l place p c) (dest : local_type F x = some (.scalar (.int .u32)))
    (split : ∀ view r, P.holds view r → ∃ q bytes, ∃ carry : Pred C,
      p.address % (layout_for D c).align = 0 ∧ DecodesAs D c valid bytes ∧
      (bytes_at C q p (layout_for D c).size bytes ∗ carry).holds view r ∧
      Entails (bytes_at C q p (layout_for D c).size bytes ∗ carry) P) :
    Triple L claim P
      (run_statement (context_for F) F.locals (.assign x (.variant_at place)) l)
      (fun flow => given (∃ k, k < s.variants.length ∧ (∃ fs, valid (.aggregate c k fs)) ∧
        flow = .normally (Denotation.update l x (.int .u32 (.pos k)))) P) := by
  apply tag.loadWith (valid := valid) machine atPlace dest
  intro view r own
  obtain ⟨q,bytes,rest,aligned,decoded,raw,back⟩ := split view r own
  refine ⟨q,bytes,rest,aligned,decoded,raw,?_⟩
  rintro k small ⟨_,_,ok,fs,rfl⟩ u h v
  exact ⟨⟨k,small,⟨fs,ok⟩,rfl⟩,back u h v⟩

/-- Keep the selected constructor in the referent until the client
    has finished the reads that depend on the discriminant. -/
def SelectedValue (valid : Value → Prop) (c : Concrete) (k : Nat) (v : Value) :=
  valid v ∧ ∃ fs, v = .aggregate c k fs

theorem TagLayout.focus (tag : TagLayout D c s) {exclusive : Bool}
    (machine : L.machine_state = machine_state C m)
    (atPlace : Located F l place p c) (dest : local_type F x = some (.scalar (.int .u32))) :
    Triple L claim (ReferentAs C D c valid exclusive (.ptr p) ∗ carry)
      (run_statement (context_for F) F.locals (.assign x (.variant_at place)) l)
      (fun flow => someA fun k => given (k < s.variants.length ∧
        flow = .normally (Denotation.update l x (.int .u32 (.pos k))))
        (ReferentAs C D c (SelectedValue valid c k) exclusive (.ptr p) ∗ carry)) := by
  apply tag.loadWith (valid := valid) machine atPlace dest
  rintro view r ⟨left,right,together,⟨other,q,bytes,⟨eq,aligned,decoded⟩,owns⟩,carried⟩
  cases eq
  refine ⟨if exclusive then .whole else q,bytes,carry,aligned,decoded,
    ⟨left,right,together,owns,carried⟩,?_⟩
  rintro k lt actual u bank ⟨a,b,h,ha,hb⟩
  exact ⟨k,⟨lt,rfl⟩,a,b,h,⟨p,q,bytes,⟨rfl,aligned,actual⟩,ha⟩,hb⟩

theorem SelectedValue.forget {k : Nat} {exclusive : Bool} :
    Entails (ReferentAs C D c (SelectedValue valid c k) exclusive (.ptr p) ∗ carry)
      (ReferentAs C D c valid exclusive (.ptr p) ∗ carry) := by
  rintro view r ⟨a,b,h,⟨other,q,bytes,⟨eq,aligned,v,decoded,ok⟩,owns⟩,carried⟩
  exact ⟨a,b,h,⟨other,q,bytes,⟨eq,aligned,v,decoded,ok.1⟩,owns⟩,carried⟩

theorem TagLayout.load (tag : TagLayout D c s) {exclusive : Bool}
    (machine : L.machine_state = machine_state C m)
    (atPlace : Located F l place p c) (dest : local_type F x = some (.scalar (.int .u32))) :
    let cell := ReferentAs C D c valid exclusive (.ptr p) ∗ carry
    Triple L claim cell
      (run_statement (context_for F) F.locals (.assign x (.variant_at place)) l)
      (fun flow => given (∃ k, k < s.variants.length ∧ (∃ fs, valid (.aggregate c k fs)) ∧
        flow = .normally (Denotation.update l x (.int .u32 (.pos k)))) cell) := by
  intro cell
  apply tag.loadFrom (valid := valid) machine atPlace dest
  rintro view r ⟨left,right,together,⟨other,q,bytes,⟨eq,aligned,decoded⟩,owns⟩,carried⟩
  cases eq
  refine ⟨if exclusive then .whole else q,bytes,carry,aligned,decoded,
    ⟨left,right,together,owns,carried⟩,?_⟩
  rintro u bank ⟨a,b,h,ha,hb⟩
  exact ⟨a,b,h,⟨p,q,bytes,⟨rfl,aligned,decoded⟩,ha⟩,hb⟩

variable {homes : Homes} {base : Local → Pointer} {slots : Slots C}
  {sources : Sources} {init : Local → Bool} {i : Local} {o : Origin}

/-- The selected value can itself occupy a single field of a stack home.
    Reassemble both the enclosing allocation and the bytes outside its tag. -/
theorem TagLayout.home (tag : TagLayout D c s) {a off parent}
    (part : StackPart D parent (sources i) off c o) (mem : (i,a,parent) ∈ homes)
    (atPlace : ∀ p, l a = some (.ptr p) → Located F l place (offset_by p off) c)
    (machine : L.machine_state = machine_state C m)
    (inv : Installed D base homes slots l) (ready : init i = true)
    (dest : local_type F x = some (.scalar (.int .u32))) :
    Triple L claim (slots sources init)
      (run_statement (context_for F) F.locals (.assign x (.variant_at place)) l)
      (fun flow => given (∃ k, k < s.variants.length ∧
        (∃ fs, HoldsValue D base o c (.aggregate c k fs)) ∧
        flow = .normally (Denotation.update l x (.int .u32 (.pos k)))) (slots sources init)) := by
  obtain ⟨p,addr,_,home⟩ := inv _ _ _ mem
  obtain ⟨rest,eq,_⟩ := home sources init
  rw [eq,ready]
  apply tag.loadFrom (valid := HoldsValue D base o c) machine (atPlace p addr) dest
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

theorem sameTag {base : Local → Pointer} {o : Origin} {v k trail}
    (old : o.Holds base v) (seen : HasTag v k trail) : admitsTag k o trail := by
  refine List.all_eq_true.mpr ?_
  rintro ⟨p,j⟩ mem
  apply decide_eq_true
  by_cases he : p = trail
  · subst p
    obtain ⟨_,_,prior⟩ := (hasTag_iff (v := v) (k := j) (path := trail)).mp
      (Origin.observed old _ mem)
    obtain ⟨_,_,now⟩ := hasTag_iff.mp seen
    cases prior.symm.trans now
    exact Or.inr rfl
  · exact Or.inl he

theorem SlotOrigin.admits_of_seen {base : Local → Pointer} {o : SlotOrigin}
    {ctx : LinkMeaning} {v k trail}
    (interpret : ∀ bits w, ctx (.variant bits) w → Link.describes w (.variant bits))
    (old : (o.render ctx).Holds base v) (seen : HasTag v k trail) :
    o.admits k trail := by
  refine Bool.and_eq_true_iff.mpr ⟨sameTag (SlotOrigin.forget old) seen,?_⟩
  cases o with
  | plain => rfl
  | saved fields marks =>
    apply List.all_eq_true.mpr
    rintro ⟨path,link⟩ mem
    cases link <;> try rfl
    case variant bits =>
      by_cases eq : path = trail
      · subst path
        obtain ⟨c,j,fs,prior,h⟩ := interpret bits _ (old.1 (_,_) mem)
        obtain ⟨_,_,now⟩ := hasTag_iff.mp seen
        cases prior.symm.trans now
        simp [h]
      · simp [eq]

/-- The bytes of an initialized slot can be focused and reassembled
    under an observation at the same key. A field may additionally
    carry evidence from its declared view. -/
def Observable (D : Declarations) (base : Local → Pointer) (slots : Slots C)
    (images : HomeOrigins) (ctx : LinkMeaning) (init : Local → Bool)
    (a : Local) (parent : Concrete) (src : Origin) (p : Pointer) :=
  ∃ (valid : Origin → Value → Prop),
    (∀ view bank, (slots (images.realize ctx) init).holds view bank →
      ∃ bytes, ∃ rest : Pred C,
        p.address % (layout_for D parent).align = 0 ∧
        DecodesAs D parent (valid (images.realize ctx a)) bytes ∧
        (bytes_at C .whole p (layout_for D parent).size bytes ∗ rest).holds view bank ∧
        ∀ o, DecodesAs D parent (valid o) bytes →
          Entails (bytes_at C .whole p (layout_for D parent).size bytes ∗ rest)
            (slots (replace (images.realize ctx) a o) init)) ∧
    (∀ v, valid (images.realize ctx a) v →
      HasType D parent v ∧ src.Holds base v ∧ (images.realize ctx a).Holds base v) ∧
    ∀ v trail k, valid (images.realize ctx a) v → HasTag v k trail →
      valid (((images.entry a).observe trail k).render ctx) v

/-- A discriminant read identifies the variant of exactly the projected
    component. The allocation is reassembled with a fact about that
    component of its original decoded value. -/
theorem TagLayout.observe (tag : TagLayout D c s) {a parent off trail src} {images : HomeOrigins} {ctx}
    (site : Observable D base slots images ctx init a parent src p)
    (atPlace : Located F l place (offset_by p off) c)
    (precise : ExactPartFrom D parent src off c trail)
    (interpret : ∀ bits w, ctx (.variant bits) w → Link.describes w (.variant bits))
    (machine : L.machine_state = machine_state C m)
    (dest : local_type F x = some (.scalar (.int .u32))) :
    Triple L claim (slots (images.realize ctx) init)
      (run_statement (context_for F) F.locals (.assign x (.variant_at place)) l)
      (fun flow => someA fun k => given (k < s.variants.length ∧ (images.entry a).admits k trail ∧
        (∃ fs, HasType D c (.aggregate c k fs)) ∧
        flow = .normally (Denotation.update l x (.int .u32 (.pos k))))
          (slots (replace (images.realize ctx) a (((images.entry a).observe trail k).render ctx)) init)) := by
  obtain ⟨valid,focus,before,remember⟩ := site
  apply tag.loadWith (valid := HasType D c) machine atPlace dest
  intro view bank own
  obtain ⟨bytes,rest,aligned,⟨v,dec,ok⟩,raw,restore⟩ := focus view bank own
  obtain ⟨typed,origin,prior⟩ := before v ok
  obtain ⟨w,hw,followed,part⟩ := precise base v typed origin
  obtain ⟨u,read,_,same⟩ := part.decode base bytes ⟨v,dec,typed,rfl⟩
  change u = w at same
  subst u
  obtain ⟨other,split⟩ := bytes_part C .whole p bytes part.fits
  rw [split,sep_assoc] at raw
  refine ⟨.whole,from_offset off bytes,other ∗ rest,part.aligned _ aligned,⟨w,read,hw⟩,raw,?_⟩
  rw [← sep_assoc,← split]
  rintro k lt ⟨_,now,actual,fields,rfl⟩ u r ⟨x,y,h,hx,hy⟩
  have seen : HasTag v k trail := by
    have found := followed []
    rw [List.append_nil,follow,Option.some.inj (read.symm.trans now)] at found
    exact hasTag_iff.mpr ⟨c,fields,found⟩
  rw [images.valid] at prior
  refine ⟨k,⟨lt,SlotOrigin.admits_of_seen interpret prior seen,⟨fields,actual⟩,rfl⟩,?_⟩
  exact restore _ ⟨v,dec,remember _ _ _ ok seen⟩ _ _ ⟨x,y,h,hx,hy⟩

end Rust.Storage.Linear
