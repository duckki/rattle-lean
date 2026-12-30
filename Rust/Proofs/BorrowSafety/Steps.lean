-- Local: Function-wide loan, origin and route lemmas.
module

public import Rust.Logic.BorrowSafety.Function

@[expose] public section
namespace Rust.Borrow.Flow
open Rattle.Language (Function Local local_types)
open Rattle.Typing (Side Key)
open Places

theorem Family.direct_path {env : Environment} {a : Loan} {p o}
    (hit : env.lookup (a.owner,a.path ++ p) = some o) : sourcePath env a p = a.path ++ p := by
  simp only [sourcePath,hit,Option.isSome_some,Bool.true_or,ite_true]
  split <;> rfl

theorem Source.accessKind_of_kind {src : Source} {s : Slot} {m : Bool}
    (h : src.kind s = some m) : src.accessKind s = some m := by
  simp [accessKind,h]

theorem Source.addressOrigin_of_kind {src : Source} {s : Slot} {m : Bool} {n : Nat}
    (h : src.kind s = some m) : src.addressOrigin n s = none := by
  simp [addressOrigin,address,h]

theorem Moving.operand {src env a unread} (h : Moving src env a unread) :
    OperandOk src env a unread := by
  unfold Moving at h
  split at h
  · exact h.1
  · exact h

theorem Route.replacement_input {r : Route} {src : Slot} (ok : r.replacement = some src) :
    (⟨src,true⟩ : Input) ∈ r.inputs := by
  unfold Route.replacement at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  next x eq =>
    split at ok <;> try contradiction
    exact (List.mem_filter.mp (show (⟨src,true⟩ : Input) ∈ r.inputs.filter Input.move from
      by simp [eq,Option.some.inj ok])).1

@[simp] theorem Origin.rebind_empty {o : Origin} {dst s} : o.rebind [] dst s = o := rfl

@[simp] theorem Origin.rebind_root {o : Origin} {ks dst s} :
    (o.rebind ks dst s).root = o.root := by
  unfold rebind
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

theorem returnsTo.active {env : Environment} {dst ks} (ok : returnsTo env dst ks)
    {k : Key} (mem : k ∈ ks) : ∃ a, env.active k = some ⟨a,false⟩ := by
  induction ks with
  | nil => contradiction
  | cons key keys ih =>
    rw [returnsTo] at ok
    split at ok <;> try contradiction
    next a h =>
      rcases List.mem_cons.mp mem with rfl | tail
      · exact ⟨a,h⟩
      have step := (Bool.and_eq_true_iff.mp ok).2
      split at step
      · next empty => simp [List.isEmpty_iff.mp empty] at tail
      · exact ih (Bool.and_eq_true_iff.mp step).2 tail

theorem replacedKeys.active {env : Environment} {r : Route} {k : Key}
    (mem : k ∈ replacedKeys env r) : ∃ a, env.active k = some ⟨a,false⟩ := by
  unfold replacedKeys at mem
  split at mem <;> try contradiction
  split at mem <;> try contradiction
  split at mem <;> try contradiction
  next ok => exact returnsTo.active (Bool.and_eq_true_iff.mp ok).1 mem

theorem Origin.rebind_ready {env : Environment} {r : Route} {s : Slot} {o : Origin}
    (under : Under r.dest s) : Ready env (o.rebind (replacedKeys env r) r.dest s) ↔ Ready env o := by
  unfold rebind
  split <;> try rfl
  split
  · next h =>
    have same := eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
    exact ⟨fun ok => ⟨ok.1,fun _ mem => replacedKeys.active (same ▸ mem)⟩,
      fun ok => ⟨ok.1,by simp⟩⟩
  simp [under]

theorem returnsTo.congr {a b : Environment} (active : a.active = b.active)
    (seen : ∀ k u, a.active k = some u → ∀ p,
      a.lookup (u.loan.owner,p) = b.lookup (u.loan.owner,p)) (dst : Slot) (ks : List Key) :
    returnsTo a dst ks = returnsTo b dst ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [returnsTo,← active,ih]
    cases h : a.active k with
    | none => rfl
    | some u =>
      obtain ⟨v,(_|_)⟩ := u
      · simp only [holder,seen _ _ h]
      · rfl

theorem returnsTo.inactive {env : Environment} (empty : ∀ k, env.active k = none)
    (d : Slot) (ks : List Key) : returnsTo env d ks = false := by
  cases ks <;> simp [returnsTo,empty]

theorem replacedKeys.inactive {env : Environment} (empty : ∀ k, env.active k = none)
    (r : Route) : replacedKeys env r = [] := by
  unfold replacedKeys
  split
  · rfl
  · split <;> simp [returnsTo.inactive empty]

@[simp] theorem replacedKeys.initial (s : Source) (n : Nat) (r : Route) :
    replacedKeys (initialAt s n) r = [] := inactive (env := initialAt s n) (fun _ => rfl) r

theorem replacedKeys.effect {r : Route} (env : Environment) (no : r.writesResult = false) :
    replacedKeys env r = [] := by
  have h : r.replacement = none := by
    simp [Route.replacement,no]
  simp [replacedKeys,h]

theorem replacedKeys.store {r : Route} (env : Environment) (p : r.dest.2.head? = some Side.behind) :
    replacedKeys env r = [] := by
  have has : r.dest.2.contains .behind = true := by
    cases h : r.dest.2 <;> simp [h] at p <;> simp [p]
  have h : r.replacement = none := by
    simp only [Route.replacement,has,Bool.not_true,Bool.and_false]
    rfl
  simp [replacedKeys,h]

@[simp] theorem refresh.unchanged (active : Key → Option Active) (o) :
    refresh active none o = o := rfl

@[simp] theorem refresh.empty (active : Key → Option Active) (i) :
    refresh active i none = none := by cases i <;> rfl

theorem changedOwner.inactive {env : Environment} (idle : ∀ k, env.active k = none) (r : Route) :
    changedOwner env r = none := by
  have no (i) : localReceiver env i = none := by
    unfold localReceiver
    split <;> simp [idle]
  unfold changedOwner
  split <;> try rfl
  split <;> simp [no]

@[simp] theorem changedOwner.initial (s : Source) (n : Nat) (r : Route) :
    changedOwner (initialAt s n) r = none := inactive (env := initialAt s n) (fun _ => rfl) r

theorem changedOwner.link {r : Route} {p} (env : Environment) (mem : p ∈ r.links) :
    changedOwner env r = none := by
  have ne : r.links.isEmpty = false := by cases h : r.links <;> simp_all
  simp [changedOwner,ne]

@[simp] theorem forwarded.owner (recent r k entry) :
    (forwarded recent r k entry).loan.owner = entry.loan.owner := by
  unfold forwarded
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

@[simp] theorem forwarded.reserved (recent r k entry) :
    (forwarded recent r k entry).reserved = entry.reserved := by
  unfold forwarded
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

theorem transferActive.origin {recent r active k u}
    (hit : transferActive recent r active k = some u) :
    ∃ v, active k = some v ∧ u.loan.owner = v.loan.owner := by
  unfold transferActive at hit
  split at hit
  · obtain ⟨v,prev,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨v,prev,forwarded.owner ..⟩
  exact ⟨u,hit,rfl⟩

theorem transferActive.empty {e : Environment} (empty : ∀ k, e.active k = none) (r : Route) :
    ∀ k, transferActive e.recent r e.active k = none := by
  intro k
  unfold transferActive
  split <;> simp [empty]

theorem transferActive.ready (e : Environment) (r : Route) (k : Key) :
    (∃ a, transferActive e.recent r e.active k = some ⟨a,false⟩) ↔
      ∃ a, e.active k = some ⟨a,false⟩ := by
  have mode (a : Active) : (∃ x, a = ⟨x,false⟩) ↔ a.reserved = false := by
    cases a
    simp
  unfold transferActive
  split
  · change (∃ a, (e.active k).map (forwarded e.recent r k) = some ⟨a,false⟩) ↔ _
    cases e.active k <;> simp only [Option.map_none,Option.map_some,Option.some.injEq,
      mode,forwarded.reserved]
  rfl

theorem CompatibleStorage.idle {groups x} :
    CompatibleStorage groups (fun _ => none) x := by
  intro k a eq
  contradiction

theorem jointStep_iff {src arity env x} : JointStep src arity env x ↔
    AllowedAt src arity env x ∧ CompatibleStorage src.storageGroups env.active x ∧
      (env.scope = none → retiring src x = true) := by
  cases h : src.storageGroups <;> cases w : env.scope <;>
    simp [JointStep,h,w,CompatibleStorage,and_assoc]

theorem joint_of_open {src arity env x} (open_ : env.scope.isSome = true)
    (valid : AllowedAt src arity env x) (ok : CompatibleStorage src.storageGroups env.active x) :
    JointStep src arity env x :=
  jointStep_iff.mpr ⟨valid,ok,fun h => by simp [h] at open_⟩

theorem Follows.valid {src f env x xs} (h : Follows src f env (x :: xs)) :
    AllowedAt src f.parameters.length env x := (jointStep_iff.mp h.1).1

theorem Follows.storage {src f env x xs} (h : Follows src f env (x :: xs)) :
    CompatibleStorage src.storageGroups env.active x := (jointStep_iff.mp h.1).2.1

end Rust.Borrow.Flow
