-- Local: Exact control and storage steps reused by the lowered RefCell fixtures.
import Rust.Proofs.Compatibility.Link
import Rust.Proofs.Compatibility.Storage.Scope
import Rust.Proofs.Compatibility.Library.RefCell.Shared

namespace Checks.RefCellTrace

open Rust Rust.Boundary Rust.Instructions Rust.Proofs Rust.References Rust.Transfers
open Rattle Rattle.Assertions Rattle.Denotation Rattle.Language Rattle.Ownership
open Rattle.Sep.Statements Rattle.Trees Rattle.Triples Rattle.Triples.State

variable {C : Type} {D : Declarations} {frame : Frame D}

local notation "ctx" => context_for frame
local notation "run" => run_body ctx frame.locals
local notation "step" => run_statement ctx frame.locals

abbrev Ledger (L : Logic (space C)) (me : Nat) := L.obligations me []
abbrev put := @Denotation.update Value
abbrev home (i : Nat) (ty : Ty) : Place := .deref (.copy i) ty

def InBounds (D : Declarations) (p : Pointer) : Prop :=
  0 < p.address ∧ p.address + 16 < address_space D.target

def exactFlow (f : Flow) (P : Pred C) (g : Flow) : Pred C := given (g = f) P

theorem sequencing {L : Logic (space C)} {c : Claim} {P S : Pred C}
    {Q : Flow → Pred C} {s : Statement} {tail : Body} {l l' : Locals}
    (early : late_method s = none)
    (first : Triple L c P (step s l) (exactFlow (.normally l') S))
    (more : Triple L c S (run tail l') Q)
    : Triple L c P (run (.seq s tail) l) Q := by
  rw [run_body,early]
  apply Bind.bind_when first
  rintro _ rfl
  exact more

theorem pure_step {L : Logic (space C)} {c : Claim} {P : Pred C}
    {Q : Flow → Pred C} {s : Statement} {tail : Body} {l l' : Locals}
    (early : late_method s = none) (result : (step s l).raw.out.1 = .ret (.normally l'))
    (more : Triple L c P (run tail l') Q)
    : Triple L c P (run (.seq s tail) l) Q := by
  rw [run_body,early]
  change Triple L c P (step s l >>= and_then (run tail)) Q
  rw [Bind.bind_return (t := step s l) result]
  exact more

def contents (C : Type) (p : Pointer) (xs : Bytes) : Pred C :=
  bytes_at C .whole p 16 xs

theorem read_step {L : Logic (space C)} {claims : RunClaims} {c : Claim} {R : Pred C}
    {p : Pointer} {n a : Nat} {xs : Bytes} {l : Locals} {i : Nat} {rv : Rvalue}
    {v : Value} {t : Concrete} {decode : Bytes → Option Value}
    (machine : L.machine_state = machine_state C claims) (aligned : p.address % a = 0)
    (action : evaluate ctx l rv = Denotation.performs (on_memory (.load p n a)) decode)
    (load : run_rvalue D.target rv (evaluate ctx l rv) = run_action (evaluate ctx l rv))
    (resolve : decode (overwrite (range 0 n) xs (fun _ => .uninit)) = some v)
    (reg : local_type frame i = some t) (typed : HasType D t v)
    : Triple L c (bytes_at C .whole p n xs ∗ R) (step (.assign i rv) l)
        (exactFlow (.normally (Denotation.update l i v))
          (bytes_at C .whole p n xs ∗ R)) := by
  rw [run_statement,show (context_for frame).declarations.target = D.target from rfl,load,
    action]
  apply Effects.sound
  apply Effects.request (.inl (.on_world (.plain (.load p n a))))
  intro view r h
  have head : root (run_action (Denotation.performs (on_memory (.load p n a)) decode)) =
      .op (.inl (.on_world (.plain (.load p n a)))) (fun b => or_fault (decode b)) := by
    unfold Denotation.performs run_action
    rw [Bind.root_node]
    rfl
  refine ⟨_,Bind.bind_operation head _,trivial,?_⟩
  apply Rust.References.Read.load machine aligned _ view r h
  intro u bank own
  refine ⟨_,?_,rfl,own⟩
  symm
  rw [Bind.bind_return (a := v) (by rw [resolve]; rfl)]
  simp only [finish_with,write_ok reg typed,Language.bind]
  rfl

theorem store_step {L : Logic (space C)} {claims : RunClaims} {c : Claim}
    {R : Pred C} {p : Pointer} {n a : Nat} {xs ys : Bytes}
    {l : Locals} {place : Place} {src : Operand}
    (machine : L.machine_state = machine_state C claims)
    (aligned : p.address % a = 0)
    (nans : holds_of (Denotation.read ctx l src) has_nan = false)
    (action
      : store_action ctx l place src 0
        = Denotation.performs (on_memory (.store p n a ys)) (fun _ => some .unit))
    : Triple L c (bytes_at C .whole p n xs ∗ R) (step (.store place src) l)
        (exactFlow (.normally l) (bytes_at C .whole p n ys ∗ R)) := by
  rw [run_statement]
  simp only [choose_nans,nans,cond,Bind.pure_bind,action]
  apply Effects.sound
  apply Effects.request (.inl (.on_world (.plain (.store p n a ys))))
  intro view r h
  refine ⟨_,Bind.bind_operation rfl _,trivial,?_⟩
  apply Rust.References.Write.store machine aligned _ view r h
  intro u bank own
  exact ⟨_,by rw [Bind.bind_return (a := Value.unit) rfl],rfl,own⟩

theorem call_step {interpret : C → Pred C} {claims : RunClaims}
    {api : Callee → Effect C → Prop} {me id dst : Nat} {l : Locals} {args : List Operand}
    {vs : List Value} {e : Effect C} {R : Pred C} {P S : Pred C} {value : Value}
    (read : Language.traverse (Denotation.read ctx l) args = some vs)
    (dest : local_type frame dst = some e.result) (registered : api ⟨id,[]⟩ e)
    (typed : ArgumentTypes D e.params vs) (pre : Entails P (e.pre vs ∗ R))
    (post : ∀ w, e.rule.Holds D e.result vs w → w = value ∧ Entails (e.post vs w ∗ R) S)
    : let L := (Stored.setting interpret D claims (effectContracts D api)).logic
      Triple L ⟨me,partial_fold⟩ (P ∗ Ledger L me)
        (step (.call dst (.function id []) args) l)
        (exactFlow (.normally (Denotation.update l dst value)) (S ∗ Ledger L me)) := by
  intro L
  let row : L.Ghost (.call ⟨id,[]⟩ vs e.result) := ⟨e,registered,rfl,typed⟩
  apply Rust.Proofs.call_statement (F := frame) rfl rfl read dest row
    (by exact ⟨fun _ => rfl,.inl trivial⟩)
  · change Entails (P ∗ Ledger L me) ((e.pre vs ∗ Ledger L me) ∗ R)
    rw [show (e.pre vs ∗ Ledger L me) ∗ R = (e.pre vs ∗ R) ∗ Ledger L me by ac_rfl]
    exact Assertions.frame pre (entails_refl _)
  · intro _
    rw [sep_comm P]
    exact empty_obligations L me P
  · intro w
    rintro v bank ⟨a,b,j,⟨⟨typedW,rule⟩,owns⟩,rest⟩
    obtain ⟨rfl,endOwn⟩ := post w rule
    refine ⟨typedW,rfl,?_⟩
    have both : (((e.post vs w ∗ Ledger L me) ∗ R)).holds v bank := ⟨a,b,j,owns,rest⟩
    rw [show (e.post vs w ∗ Ledger L me) ∗ R =
      (e.post vs w ∗ R) ∗ Ledger L me by ac_rfl] at both
    exact Assertions.frame endOwn (entails_refl (Ledger L me)) v bank both

theorem loop_next {L : Logic (space C)} {c : Claim} {P S : Pred C} {Q : Flow → Pred C}
    {body : Body} {l l' : Locals}
    (one : Triple L c P (run body l) (exactFlow (.normally l') S))
    (more : Triple L c S (step (.loop body) l') Q)
    : Triple L c P (step (.loop body) l) Q := by
  rw [run_statement]
  let K : Locals ⊕ Flow → Pred C := fun r => given (r = .inl l') S
  apply iterate_once (post := K)
  · apply Bind.bind_when one
    rintro _ rfl
    exact Triple.ret (fun _ _ h => ⟨rfl,h⟩)
  · intro x
    apply Bind.with_fact
    rintro ⟨⟩
    exact more
  · rintro _ _ _ ⟨falsehood,_⟩
    cases falsehood

theorem loop_done {L : Logic (space C)} {c : Claim} {P S : Pred C}
    {Q : Flow → Pred C} {body : Body} {l : Locals} {v : Value}
    (one : Triple L c P (run body l) (exactFlow (.returning v) S))
    (done : Entails S (Q (.returning v)))
    : Triple L c P (step (.loop body) l) Q := by
  rw [run_statement]
  let K : Locals ⊕ Flow → Pred C := fun r => given (r = .inr (.returning v)) S
  apply iterate_once (post := K)
  · apply Bind.bind_when one
    rintro _ rfl
    exact Triple.ret (fun _ _ h => ⟨rfl,h⟩)
  · intro x
    apply Bind.with_fact
    intro falsehood
    cases falsehood
  · rintro x u r ⟨same,h⟩
    cases Sum.inr.inj same
    exact done u r h

theorem loop_abort {L : Logic (space C)} {c : Claim} {P : Pred C}
    {Q : Flow → Pred C} {body : Body} {l : Locals}
    (one : Triple L c P (run body l) (fun _ => never))
    : Triple L c P (step (.loop body) l) Q := by
  rw [run_statement]
  apply iterate_once (post := fun _ => never)
  · apply Bind.bind_triple one
    intro _
    exact (Effects.impossible (fun _ _ h => h)).sound
  · exact fun _ => (Effects.impossible (fun _ _ h => h)).sound
  · exact fun _ _ _ h => h.elim

theorem locate_home {i : Nat} {ty : Ty} {t : Concrete} {l : Locals} {p : Pointer}
    (value : l i = some (.ptr p)) (type : concrete ctx ty = some t)
    : Located frame l (home i ty) p t := by
  constructor
  · intro k
    simp only [with_place,Denotation.read,value,as_pointer,Language.bind,type,Bind.bind,
      Option.bind]
  · intro _
    rfl

theorem store_at {l : Locals} {pl : Place} {op : Operand} {p : Pointer} {t : Concrete}
    {v : Value} {xs : Bytes} {n a : Nat}
    (loc : Located frame l pl p t) (read : Denotation.read ctx l op = some v)
    (encode : (layout_for D t).encode 0 v = some xs)
    (valid : HasLayout D t) (size : (layout_for D t).size = n)
    (align : (layout_for D t).align = a)
    : store_action ctx l pl op 0
      = Denotation.performs (on_memory (.store p n a xs)) (fun _ => some .unit) := by
  rw [store_action,loc.resolve]
  have h : layout_of (context_for frame).declarations t = some (layout_for D t) := valid
  simp only [with_layout,h]
  simp only [read,Bind.bind,Option.bind,encode]
  have pair : ((layout_for D t).size,needed_align pl (layout_for D t).align) = (n,a) :=
    Prod.ext size ((loc.align _).trans align)
  exact congrArg (fun (n,a) => Denotation.performs
    (on_memory (.store p n a xs)) (fun _ => some .unit))
    pair

theorem load_at {l : Locals} {pl : Place} {p : Pointer} {t : Concrete} {n a : Nat}
    (loc : Located frame l pl p t)
    (valid : HasLayout D t) (size : (layout_for D t).size = n)
    (align : (layout_for D t).align = a)
    : evaluate ctx l (.load pl)
      = Denotation.performs (on_memory (.load p n a)) (layout_for D t).decode := by
  rw [evaluate,loc.resolve]
  have h : layout_of (context_for frame).declarations t = some (layout_for D t) := valid
  simp only [with_layout,h]
  have pair : ((layout_for D t).size,needed_align pl (layout_for D t).align) = (n,a) :=
    Prod.ext size ((loc.align _).trans align)
  exact congrArg (fun (n,a) => Denotation.performs
    (on_memory (.load p n a)) (layout_for D t).decode)
    pair

theorem given_eq_true {prop : Prop} (P : Pred C) (h : prop) : given prop P = P :=
  assertion_eq (fun _ _ hp => hp.2) (fun _ _ hp => ⟨h,hp⟩)

def stackToken (C : Type) (p : Pointer) := allocation C .stack p 16

def inSlot (C : Type) (p : Pointer) (xs : Bytes) :=
  contents C p xs ∗ stackToken C p

def withSlot (C : Type) (p : Pointer) (P : Pred C) : Pred C :=
  someA fun xs : Bytes => inSlot C p xs ∗ P

theorem scope {L : Logic (space C)} {claims : RunClaims} {c : Claim}
    {l : Locals} {i : Nat} {ty : Ty} {t : Concrete} {body : Body}
    {P : Pred C} {Q : Flow → Pred C}
    (machine : L.machine_state = machine_state C claims) (platform : L.target = D.target)
    (dest : local_type frame i = some (.scalar .non_null))
    (decl : concrete ctx ty = some t) (valid : HasLayout D t)
    (size : (layout_for D t).size = 16) (align : (layout_for D t).align = 8)
    (inside
      : ∀ p,
          InBounds D p
          → p.address % 8 = 0
          → ∀ xs,
              Triple L c (inSlot C p xs ∗ P) (run body (put l i (.ptr p)))
                (fun flow => withSlot C p (Q flow)))
    : Triple L c P (step (.with_storage i ty body) l) Q := by
  apply Rust.Storage.with_storage (F := frame) machine platform dest decl valid
  intro p bounds
  rw [size] at bounds
  change Triple L c (StorageFor C D t p ∗ allocation C .stack p (layout_for D t).size ∗ P)
    (run body (put l i (.ptr p))) _
  rw [show StorageFor C D t p = given (p.address % 8 = 0) (someA (contents C p)) by
    change given (p.address % (layout_for D t).align = 0)
      (someA (bytes_at C .whole p (layout_for D t).size)) = _
    rw [size,align]; rfl]
  rw [size]
  let storage := given (p.address % 8 = 0) (someA (contents C p))
  change Triple L c (storage ∗ (stackToken C p ∗ P)) _
    (fun flow => storage ∗ (stackToken C p ∗ Q flow))
  rw [← sep_assoc storage (stackToken C p) P]
  simp only [← sep_assoc storage (stackToken C p)]
  let S := fun choice : (p.address % 8 = 0) ×' Bytes => inSlot C p choice.2 ∗ P
  apply Bind.consequence (P := someA S) _ (unpack (post := _) (fun x => ?_))
    (fun _ => entails_refl _)
  · rintro v r ⟨a,b,j,⟨d,e,k,⟨aligned,xs,bytes⟩,token⟩,other⟩
    exact ⟨⟨aligned,xs⟩,a,b,j,⟨d,e,k,bytes,token⟩,other⟩
  · apply Bind.consequence (entails_refl _) (inside p bounds x.1 x.2)
    rintro flow v r ⟨ys,a,b,j,⟨d,e,k,bytes,token⟩,other⟩
    exact ⟨a,b,j,⟨d,e,k,⟨x.1,ys,bytes⟩,token⟩,other⟩

theorem bytes_congr {a b : Bytes} (size : Nat) (p : Pointer)
    (eq : ∀ i, i < size → a i = b i)
    : bytes_at C .whole p size a = bytes_at C .whole p size b := by
  induction size with
  | zero => rfl
  | succ n ih =>
      change byte_at C .whole (offset_by p n) (a n) ∗ bytes_at C .whole p n a =
        byte_at C .whole (offset_by p n) (b n) ∗ bytes_at C .whole p n b
      rw [eq n (Nat.lt_succ_self n),
        ih (fun i h => eq i (Nat.lt_trans h (Nat.lt_succ_self n)))]

end Checks.RefCellTrace
