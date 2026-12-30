-- Local: Recover the selected Rattle constructor and all of its typed fields.
module

public import Rust.Proofs.Coverage.Variants
public import Rust.Proofs.Compatibility.Transfers.Safety

@[expose] public section
namespace Rust.Coverage.Encoding
open Rattle Rattle.Language Rattle.Sep.Statements Rust.References Rust.Transfers

variable {D : Declarations} {c : Concrete} {vs : List (List Concrete)}

def compatible (D : Declarations) (c : Concrete) (vs : List (List Concrete)) :=
  Layouts.plain D c && (shape_of D c).any fun s =>
    leb s.size (max_type_size D.target) &&
      decide (s.variants.map List.length = vs.map List.length)

theorem decode {v} (types : variants_of D c = some vs) (ok : compatible D c vs)
    (typed : HasType D c v) :
    ∃ k ts values, v = .aggregate c k values ∧ vs[k]? = some ts ∧
      ∀ (i : Nat) t, ts[i]? = some t → HasLayout D t →
        ∃ w, (from_values values)[i]? = some w ∧ HasType D t w := by
  simp only [compatible,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨plain,s,shape,small,counts⟩ := ok
  have rep := Layouts.representation plain shape (by simp [if_small,only_if,small])
  obtain ⟨_,bytes,enc⟩ := typed
  simp only [layout_for,rep,Option.getD_some,aggregate_layout] at enc
  cases v <;> try contradiction
  case aggregate own k values =>
    by_cases eq : own = c
    · subst own
      simp only [same_type,decide_true,Bool.cond_true,encode_variant] at enc
      obtain ⟨fs,hit,more⟩ := Option.bind_eq_some_iff.mp enc
      obtain ⟨data,good,_⟩ := Option.bind_eq_some_iff.mp more
      have lengths := congrArg (fun l => l[k]?) counts
      simp only [List.getElem?_map,hit,Option.map_some] at lengths
      obtain ⟨ts,atType,sz⟩ := Option.map_eq_some_iff.mp lengths.symm
      have layout := Layouts.fields plain types shape atType hit sz.symm
      refine ⟨k,ts,values,rfl,atType,?_⟩
      intro i t ty placed
      have part := congrArg (fun l => l[i]?) layout
      simp only [List.getElem?_map,ty,Option.map_some] at part
      obtain ⟨f,index,child⟩ := Option.map_eq_some_iff.mp part
      obtain ⟨w,read,bs,encoded⟩ := encoded_field index good
      exact ⟨w,read,placed,bs,by rwa [← child]⟩
    · simp [same_type,eq] at enc

/-- An empty field rules out its entire constructor. The inhabited bit
    prunes the search. The proof checks the encoding of every variant. -/
def empty (D : Declarations) : Nat → Concrete → Bool
  | 0,c => noConstructor D c
  | fuel+1,c => noConstructor D c || (!(layout_for D c).inhabited &&
      (variants_of D c).any fun vs =>
        compatible D c vs && vs.all fun ts =>
          ts.any fun t => (layout_of D t).isSome && empty D fuel t)

theorem emptyField_absurd {n values} {ts : List Concrete}
    (fields : ∀ (i : Nat) t, ts[i]? = some t → HasLayout D t →
      ∃ w, (from_values values)[i]? = some w ∧ HasType D t w)
    (ih : ∀ {c v}, empty D n c → HasType D c v → False)
    (bad : ∃ t ∈ ts, (∃ l, layout_of D t = some l) ∧ empty D n t = true) :
    False := by
  obtain ⟨t,mem,⟨_,layout⟩,none⟩ := bad
  obtain ⟨i,index⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨w,_,child⟩ := fields i t index (by simp [HasLayout,layout_for,layout])
  exact ih none child

theorem empty_sound {n v} (ok : empty D n c) (typed : HasType D c v) : False := by
  induction n generalizing c v with
  | zero => exact noConstructor_sound ok typed
  | succ n ih =>
    simp only [empty,Bool.or_eq_true,Bool.and_eq_true,Option.any_eq_true,
      List.all_eq_true,List.any_eq_true,Option.isSome_iff_exists] at ok
    rcases ok with direct | ⟨_,vs,types,shape,bad⟩
    · exact noConstructor_sound direct typed
    obtain ⟨k,ts,_,_,hit,fields⟩ := decode types shape typed
    exact emptyField_absurd fields ih (bad ts (List.mem_of_getElem? hit))

/-- A product with one empty field cannot be the payload of the
    observed constructor, even if the enclosing enum is inhabited. -/
def emptyPayload (D : Declarations) (vs : List (List Concrete)) (k : Nat) : Bool :=
  vs[k]?.any fun ts => ts.any fun t => (layout_of D t).isSome && empty D 8 t

def excluded (D : Declarations) (c : Concrete) (k : Nat) : Bool :=
  (variants_of D c).any fun vs => compatible D c vs && emptyPayload D vs k

theorem excluded_sound {k} (ok : excluded D c k)
    (typed : ∃ fs, HasType D c (.aggregate c k fs)) : False := by
  simp only [excluded,emptyPayload,Bool.and_eq_true,Option.any_eq_true,List.any_eq_true,
    Option.isSome_iff_exists] at ok
  obtain ⟨vs,types,shape,ts,hit,bad⟩ := ok
  obtain ⟨_,typed⟩ := typed
  obtain ⟨_,_,_,eq,slot,fields⟩ := decode types shape typed
  cases eq
  cases Option.some.inj (slot.symm.trans hit)
  exact emptyField_absurd fields empty_sound bad

end Rust.Coverage.Encoding
