-- Local: Resolve symbolic aggregate fields by substitution in the linked type table.
module

public import Rust.Proofs.Coverage.LinkedFrame

@[expose] public section
namespace Rust.Coverage.Symbolic
open Rattle Rattle.Language Rattle.Sep.Statements

variable {D : Declarations} {F : Frame D}

private theorem arguments_roundtrip (xs : List Concrete) :
    from_args (to_args xs) = xs := by
  induction xs <;> simp [from_args,to_args, *]

private theorem added {T : Target} {part : Concrete → Nat → Option Concrete}
    (terms : List Term) (env : Environment) :
    ∃ suffix, add_terms T part terms env = env ++ suffix := by
  induction terms generalizing env with
  | nil => exact ⟨[],by simp [add_terms]⟩
  | cons t ts ih =>
    obtain ⟨more,h⟩ := ih (env ++ [concrete_term T part env t])
    exact ⟨_ :: more,by rw [add_terms,h,List.append_assoc]; rfl⟩

private theorem termAt {T : Target} {part : Concrete → Nat → Option Concrete}
    {terms : List Term} {n : Nat} {term : Term} (atIndex : terms[n]? = some term)
    (env : Environment) :
    ∃ pre tail, add_terms T part terms env = pre ++ concrete_term T part pre term :: tail ∧
      pre.length = env.length + n := by
  induction terms generalizing env n with
  | nil => simp at atIndex
  | cons t ts ih =>
    cases n with
    | zero =>
      simp at atIndex
      subst t
      obtain ⟨more,h⟩ := added (T := T) (part := part) ts (env ++ [concrete_term T part env term])
      exact ⟨env,more,by rw [add_terms,h,List.append_assoc]; rfl,rfl⟩
    | succ n =>
      obtain ⟨pre,tail,h,length⟩ := ih (n := n) atIndex (env ++ [concrete_term T part env t])
      refine ⟨pre,tail,h,?_⟩
      simp only [List.length_append,List.length_cons,List.length_nil] at length
      omega

private theorem atLookup {env : Environment} {i : Nat} {c : Concrete} (found : lookup env i = some c) :
    env[i]? = some (some c) := by
  cases h : env[i]? <;> simp [lookup,h,Language.bind] at found
  subst_vars
  rfl

private theorem lookup_extend {env : Environment} {i : Nat} {c : Concrete}
    (found : lookup env i = some c) (more : Environment) : lookup (env ++ more) i = some c := by
  have get := atLookup found
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp get
  simp [lookup,List.getElem?_append_left lt,get,Language.bind]

private theorem index_of_traverse {α β : Type} {xs : List α} {ys : List β} {f : α → Option β}
    (h : Language.traverse f xs = some ys) :
    ys.length = xs.length ∧ ∀ (i : Nat) x, xs[i]? = some x → ∃ y, ys[i]? = some y ∧ f x = some y := by
  induction xs generalizing ys with
  | nil => cases h; simp
  | cons a rest ih =>
    cases head : f a <;> cases tail : Language.traverse f rest <;>
      simp [Language.traverse,head,tail,Language.bind] at h
    subst ys
    obtain ⟨size,items⟩ := ih tail
    refine ⟨by simp [size],?_⟩
    rintro (_|i) x get
    · simp at get
      subst x
      exact ⟨_,rfl,head⟩
    exact items i x get

private theorem traverse_map {α β γ : Type} {xs : List α} {ys : List β}
    {f : α → Option β} {g : α → Option γ} {resolve : β → γ}
    (h : Language.traverse f xs = some ys)
    (runs : ∀ x y, f x = some y → g x = some (resolve y)) :
    Language.traverse g xs = some (ys.map resolve) := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons a rest ih =>
    cases head : f a <;> cases tail : Language.traverse f rest <;>
      simp [Language.traverse,head,tail,Language.bind] at h
    subst ys
    simp [Language.traverse,runs _ _ head,ih tail,Language.bind]

/-- The symbolic type is a term in this body's environment. Only a
    successful lookup is used to recover an actual type. -/
def resolve (F : Frame D) (t : Ty) : Concrete :=
  (concrete_type D.target F.environment t).getD F.result

theorem resolve_eq {t c} (h : concrete_type D.target F.environment t = some c) :
    resolve F t = c := by simp [resolve,h]

/-- Expand a type term independent of the generic environment. A reference
    field can use a term index where the local uses a direct non-null type. -/
def closed : Ty → Bool
  | .generic _ => false
  | .array t _ | .simd t _ | .maybe_uninit t => closed t
  | _ => true

theorem closed_eq (target : Target) (pre env : Environment) {t : Ty} (ok : closed t) :
    concrete_type target pre t = concrete_type target env t := by
  induction t <;> simp only [closed] at ok <;> first
    | rfl
    | contradiction
    | simp only [concrete_type, *]

theorem closed_resolved {t : Ty} (ok : closed t) (env : Environment) :
    concrete_type D.target env t = some (resolve F t) := by
  rw [closed_eq D.target env F.environment ok]
  have defined : (concrete_type D.target F.environment t).isSome := by
    induction t <;> simp only [closed] at ok <;> try contradiction
    all_goals first
      | rfl
      | rename_i ih
        obtain ⟨c,h⟩ := Option.isSome_iff_exists.mp (ih ok)
        simp [concrete_type,h,Language.bind]
  obtain ⟨c,h⟩ := Option.isSome_iff_exists.mp defined
  rw [resolve_eq (F := F) h,h]

def fieldType (indices : List Nat) (ty : Ty) : Option Ty :=
  if closed ty then some ty else
    match ty with
    | .generic i => indices[i]?.map Ty.generic
    | _ => none

def repeated (g : Generics) (element count : Nat) : Option (List (List Ty)) := do
  guard (g.parameter_count ≤ count)
  let some (.const_term n) := g.terms[count - g.parameter_count]? | none
  return [List.replicate n (.generic element)]

def variants (D : Declarations) (g : Generics) : Ty → Option (List (List Ty))
  | .generic i => do
    guard (g.parameter_count ≤ i)
    match g.terms[i - g.parameter_count]? with
    | some (.named_term id indices) =>
      let decl ← D.types id
      guard (decl.generics = ⟨indices.length,[]⟩)
      Language.traverse (Language.traverse (fieldType indices)) decl.variants
    | some (.array_term elt count) | some (.simd_term elt count) => repeated g elt count
    | _ => none
  | _ => none

private theorem earlier {g : Generics} {actuals : List Concrete} {i : Nat} {t : Term}
    (env : instantiate D g actuals = some F.environment)
    (bound : g.parameter_count ≤ i)
    (term : g.terms[i - g.parameter_count]? = some t) :
    ∃ pre rest, F.environment = pre ++ rest ∧
      lookup F.environment i = concrete_term D.target (part_of D D.limits.max_type_depth) pre t := by
  let part := part_of D D.limits.max_type_depth
  have size : actuals.length = g.parameter_count := by
    by_cases ne : actuals.length = g.parameter_count
    · exact ne
    simp [instantiate,environment_by,only_if,eqb,ne] at env
  have eq : add_terms D.target part g.terms (actuals.map some) = F.environment := by
    simpa [instantiate,environment_by,only_if,part,eqb,size] using env
  obtain ⟨pre,tail,split,len⟩ := termAt (T := D.target) (part := part) term (actuals.map some)
  rw [eq] at split
  rw [List.length_map,size] at len
  have length : pre.length = i := by omega
  exact ⟨pre,_,split,by rw [split,← length]; simp [lookup,Language.bind,part]⟩

private theorem named {g : Generics} {actuals : List Concrete} {i id : Nat}
    {indices : List Nat} {c : Concrete}
    (env : instantiate D g actuals = some F.environment)
    (bound : g.parameter_count ≤ i)
    (term : g.terms[i - g.parameter_count]? = some (.named_term id indices))
    (typed : concrete_type D.target F.environment (.generic i) = some c) :
    ∃ args, c = .instance_of id (to_args args) ∧ args.length = indices.length ∧
      ∀ (j : Nat) idx, indices[j]? = some idx → ∃ value, args[j]? = some value ∧
        lookup F.environment idx = some value := by
  obtain ⟨pre,rest,split,atHead⟩ := earlier env bound term
  change lookup F.environment i = some c at typed
  rw [typed] at atHead
  symm at atHead
  cases h : Language.traverse (lookup pre) indices <;>
    simp [concrete_term,h,Language.bind] at atHead
  obtain ⟨count,all⟩ := index_of_traverse h
  refine ⟨_,atHead.symm,count,?_⟩
  intro j idx get
  obtain ⟨v,hv,k⟩ := all j idx get
  exact ⟨v,hv,by rw [split]; exact lookup_extend k _⟩

/-- The index of a named type is independent of its arguments. A
    parameter or an array with a similar shape has no such index. -/
def namedIndex (g : Generics) : Ty → Option Nat
  | .generic i => do
    guard (g.parameter_count ≤ i)
    let .named_term id _ ← g.terms[i - g.parameter_count]? | none
    return id
  | _ => none

theorem namedIndex_sound {g args t c id} (env : instantiate D g args = some F.environment)
    (typed : concrete_type D.target F.environment t = some c) (ok : namedIndex g t = some id) :
    ∃ values, c = .instance_of id (to_args values) := by
  unfold namedIndex at ok
  split at ok <;> try contradiction
  rename_i i
  by_cases bound : g.parameter_count ≤ i
  case neg => simp [guard,bound] at ok; contradiction
  cases h : g.terms[i - g.parameter_count]? with
  | none => simp [guard,bound,h] at ok
  | some term =>
    cases term <;> simp [guard,bound,h] at ok
    subst id
    obtain ⟨_,same,_⟩ := named env bound h typed
    exact ⟨_,same⟩

/-- `as_struct` for a Rattle intrinsic requires a named product.
    An array with the same two field types does not qualify. -/
def product (D : Declarations) (g : Generics) (t : Ty) : Bool :=
  (namedIndex g t).any fun id => (D.types id).any fun decl => eqb decl.variants.length 1

theorem product_sound {g args t c} (env : instantiate D g args = some F.environment)
    (typed : concrete_type D.target F.environment t = some c) (ok : product D g t) :
    Denotation.as_struct (context_for F) c = some c := by
  simp only [product,Option.any_eq_true] at ok
  obtain ⟨id,hit,decl,h,single⟩ := ok
  obtain ⟨_,rfl⟩ := namedIndex_sound env typed hit
  simpa [Denotation.as_struct,context_for,h,Language.bind,only_if] using single

/-- Const-generic parameters can vary. Only a literal from the term
    table has a fixed value across all substitutions. -/
theorem const_lookup {g args i n} (env : instantiate D g args = some F.environment)
    (bound : g.parameter_count ≤ i) (entry : g.terms[i - g.parameter_count]? = some (.const_term n))
    (valid : fits_usize D.target n) :
    Language.bind (lookup F.environment i) as_const = some n := by
  obtain ⟨_,_,_,found⟩ := earlier env bound entry
  simp [found,concrete_term,only_if,valid,Language.bind,as_const]

/-- Array repetition requires a known element type. The length may
    be a constant argument supplied only at instantiation. -/
def arrayElement (g : Generics) : Ty → Option Ty
  | .array t _ => some t
  | .generic i => do
    guard (g.parameter_count ≤ i)
    let some (.array_term elt _) := g.terms[i - g.parameter_count]? | none
    return .generic elt
  | _ => none

/-- The bound is available uniformly only when it is a literal. -/
def arrayLength (g : Generics) : Ty → Option Nat
  | .array _ n => some n
  | .generic i => do
    guard (g.parameter_count ≤ i)
    let some (.array_term _ count) := g.terms[i - g.parameter_count]? | none
    guard (g.parameter_count ≤ count)
    let some (.const_term n) := g.terms[count - g.parameter_count]? | none
    return n
  | _ => none

theorem arrayElement_sound {g args t c elem}
    (env : instantiate D g args = some F.environment)
    (typed : concrete_type D.target F.environment t = some c)
    (selected : arrayElement g t = some elem) :
    ∃ n, c = .array_of (resolve F elem) n ∧ ∀ k, arrayLength g t = some k → n = k := by
  cases t <;> try contradiction
  case array t n =>
    have eq : t = elem := Option.some.inj selected
    subst elem
    cases h : concrete_type D.target F.environment t <;>
      simp [concrete_type,h,Language.bind] at typed
    exact ⟨n,by rw [resolve_eq (F := F) h]; exact typed.symm,fun k e => Option.some.inj e⟩
  case generic i =>
    by_cases bound : g.parameter_count ≤ i
    case neg => simp [arrayElement,guard,bound] at selected; contradiction
    cases term : g.terms[i - g.parameter_count]? with
    | none => simp [arrayElement,guard,term,bound] at selected
    | some k =>
      cases k <;> simp [arrayElement,guard,term,bound] at selected
      rename_i elt count
      obtain ⟨pre,rest,split,found⟩ := earlier env bound term
      rw [concrete_type,found,concrete_term] at typed
      cases a : lookup pre elt <;> cases b : Language.bind (lookup pre count) as_const <;>
        simp only [a,b] at typed <;> simp [Language.bind] at typed
      have actual := lookup_extend a rest
      rw [← split] at actual
      subst elem
      rw [resolve_eq (F := F) (t := .generic elt) actual]
      refine ⟨_,typed.symm,?_⟩
      intro k size
      by_cases declared : g.parameter_count ≤ count
      case neg => simp [arrayLength,bound,term,guard,declared] at size; contradiction
      cases lit : g.terms[count - g.parameter_count]? with
      | none => simp [arrayLength,guard,bound,term,declared,lit] at size
      | some d =>
        cases d <;> simp [arrayLength,guard,bound,term,declared,lit] at size
        subst k
        obtain ⟨_,_,_,value⟩ := earlier env declared lit
        cases entry : lookup pre count with
        | none => simp [entry,Language.bind] at b
        | some c =>
          have h := lookup_extend entry rest
          rw [← split,value,concrete_term] at h
          simp [only_if] at h
          obtain ⟨_,rfl⟩ := h
          simpa [entry,Language.bind,as_const] using b.symm

private theorem map_repeated {α β : Type} (f : α → β) (x : α) (n : Nat) :
    (List.replicate n x).map f = «repeat» n (f x) := by
  induction n <;> simp only [List.replicate_zero,List.map_nil,List.replicate_succ,«repeat»,List.map_cons, *]

/-- Array and SIMD elements can be parameters. Only the number of fields
    must be fixed by the term table. Lookups come from the prefix in
    scope when the aggregate was defined. -/
private theorem repeated_sound {g : Generics} {args : List Concrete} {pre rest : Environment}
    {elt count : Nat} {table c} (wrap : Concrete → Nat → Concrete)
    (shape : ∀ x n, variants_of D (wrap x n) = some [«repeat» n x])
    (env : instantiate D g args = some F.environment) (split : F.environment = pre ++ rest)
    (ok : repeated g elt count = some table)
    (ty : Language.bind (lookup pre elt) (fun x =>
        Language.bind (Language.bind (lookup pre count) as_const)
          (fun n => some (wrap x n))) = some c) :
    variants_of D c = some (table.map (List.map (resolve F))) := by
  by_cases bound : g.parameter_count ≤ count
  case neg => simp [repeated,guard,bound] at ok; contradiction
  cases t : g.terms[count - g.parameter_count]? with
  | none => simp [repeated,guard,bound,t] at ok
  | some term =>
    cases term <;> simp [repeated,guard,bound,t] at ok
    rename_i n
    obtain ⟨_,_,_,found⟩ := earlier env bound t
    cases a : lookup pre elt <;> cases b : lookup pre count <;> simp [a,b,Language.bind] at ty
    have size := lookup_extend b rest
    rw [← split,found,concrete_term] at size
    simp [only_if] at size
    obtain ⟨_,rfl⟩ := size
    subst table
    simp only [as_const,Option.some.injEq] at ty
    have actual := lookup_extend a rest
    rw [← split] at actual
    rw [← ty,shape]
    simp only [List.map_cons,List.map_nil,map_repeated,resolve_eq (F := F) (t := .generic elt) actual]

/-- A declared array uses a different source path from a product,
    even if they have identical field types and layout. -/
theorem variants_array {g : Generics} {args : List Concrete} {ty table c}
    (env : instantiate D g args = some F.environment)
    (ok : variants D g ty = some table)
    (typed : concrete_type D.target F.environment ty = some c) :
    (c matches .array_of ..) = (arrayElement g ty).isSome := by
  unfold variants at ok
  split at ok <;> try contradiction
  rename_i i
  by_cases bound : g.parameter_count ≤ i
  case neg => simp [guard,bound] at ok; contradiction
  cases t : g.terms[i - g.parameter_count]? with
  | none => simp [guard,bound,t] at ok
  | some term =>
    obtain ⟨pre,_,_,found⟩ := earlier env bound t
    change lookup F.environment i = some c at typed
    rw [found] at typed
    cases term <;> simp [guard,bound,t,Option.bind_eq_some_iff] at ok
    all_goals
      have bind {α β : Type} (v : Option α) (f : α → Option β) :
          Language.bind v f = Option.bind v f := by cases v <;> rfl
      simp only [concrete_term,bind,Option.bind_eq_some_iff,Option.some.injEq] at typed
      obtain ⟨_,_,rest⟩ := typed
      first | subst c | obtain ⟨_,_,rfl⟩ := rest
      simp [arrayElement,guard,bound,t]

/-- Interpretation commutes with selecting every variant of a declaration.
    The caller does not supply an instance-specific field correspondence. -/
theorem variants_sound {g : Generics} {args : List Concrete} {ty table c}
    (env : instantiate D g args = some F.environment)
    (ok : variants D g ty = some table)
    (typed : concrete_type D.target F.environment ty = some c) :
    variants_of D c = some (table.map (List.map (resolve F))) := by
  unfold variants at ok
  split at ok <;> try contradiction
  rename_i i
  by_cases bound : g.parameter_count ≤ i
  case neg => simp [guard,bound] at ok; contradiction
  cases t : g.terms[i - g.parameter_count]? with
  | none => simp [guard,bound,t] at ok
  | some term =>
    cases term <;> simp [guard,bound,t,Option.bind_eq_some_iff] at ok
    case array_term =>
      obtain ⟨pre,rest,split,found⟩ := earlier env bound t
      change lookup F.environment i = some c at typed
      rw [found] at typed
      exact repeated_sound .array_of (fun _ _ => rfl) env split ok typed
    case simd_term =>
      obtain ⟨pre,rest,split,found⟩ := earlier env bound t
      change lookup F.environment i = some c at typed
      rw [found] at typed
      exact repeated_sound .simd_of (fun _ _ => rfl) env split ok typed
    rename_i id indices
    obtain ⟨decl,definition,shape,fields⟩ := ok
    obtain ⟨actual,rfl,len,get⟩ := named env bound t typed
    have inst : instantiate D decl.generics actual = some (actual.map some) := by
      simp [instantiate,environment_by,shape,only_if,eqb,len,add_terms]
    simp only [variants_of,definition,arguments_roundtrip,inst,Option.bind_eq_bind,Option.bind_some]
    apply traverse_map fields
    intro types names good
    apply traverse_map good
    intro x name field
    unfold fieldType at field
    split at field
    · rename_i fixed
      cases field
      exact closed_resolved fixed _
    cases x <;> try contradiction
    rename_i j
    obtain ⟨idx,atIndex,rfl⟩ := Option.map_eq_some_iff.mp field
    obtain ⟨v,hit,look⟩ := get _ _ atIndex
    have resolveTy : resolve F (.generic idx) = v := resolve_eq look
    simp [concrete_type,lookup,List.getElem?_map,hit,Language.bind,resolveTy]


def normalize (g : Generics) : Ty → Ty
  | .generic i =>
    if g.parameter_count ≤ i then
      match g.terms[i - g.parameter_count]? with
      | some (.type_term t) => if closed t then t else .generic i
      | _ => .generic i
    else .generic i
  | t => t

theorem normalize_eq {g args} (env : instantiate D g args = some F.environment) (t : Ty) :
    resolve F (normalize g t) = resolve F t := by
  cases t <;> try rfl
  case generic i =>
    rw [normalize]
    split <;> try rfl
    rename_i bound
    split <;> try rfl
    rename_i ty term
    split <;> try rfl
    rename_i closedTy
    obtain ⟨_,_,_,atIndex⟩ := earlier env bound term
    rw [concrete_term,closed_eq _ _ F.environment closedTy] at atIndex
    simp [resolve,concrete_type,atIndex]

/-- Evaluate a type only when its entire representation is independent
    of the caller's arguments. A named product may refer to earlier
    terms, even in a function with unrelated type parameters. -/
def fixedType (D : Declarations) (g : Generics) : Nat → Ty → Option Concrete
  | 0,_ => none
  | fuel+1,t =>
    if closed (normalize g t) then concrete_type D.target [] (normalize g t) else do
      let .generic i := t | none
      guard (g.parameter_count ≤ i)
      let .named_term id indices ← g.terms[i - g.parameter_count]? | none
      let args ← Language.traverse (fun j => fixedType D g fuel (.generic j)) indices
      return .instance_of id (to_args args)

theorem fixedType_sound {g actuals t fuel c u} (env : instantiate D g actuals = some F.environment)
    (typed : concrete_type D.target F.environment t = some c)
    (found : fixedType D g fuel t = some u) : c = u := by
  induction fuel generalizing t c u with
  | zero => contradiction
  | succ fuel ih =>
    unfold fixedType at found
    split at found
    · rename_i closedTy
      rw [← resolve_eq (F := F) typed,← normalize_eq env t]
      exact resolve_eq ((closed_eq D.target F.environment [] closedTy).trans found)
    cases t <;> try contradiction
    rename_i i _
    by_cases bound : g.parameter_count ≤ i
    case neg => simp [guard,bound] at found; contradiction
    cases entry : g.terms[i - g.parameter_count]? with
    | none => simp [guard,bound,entry] at found
    | some term =>
      cases term <;> simp [guard,bound,entry] at found
      rename_i id indices
      obtain ⟨args,rfl,size,values⟩ := named env bound entry typed
      cases h : Language.traverse (fun j => fixedType D g fuel (.generic j)) indices with
      | none => simp [h] at found
      | some computed =>
        simp [h] at found
        subst u
        obtain ⟨length,items⟩ := index_of_traverse h
        have eq : args = computed := by
          apply List.ext_getElem (size.trans length.symm)
          intro j a b
          have hit := List.getElem?_eq_getElem (show j < indices.length by omega)
          obtain ⟨v,atV,get⟩ := values j _ hit
          obtain ⟨w,atW,res⟩ := items j _ hit
          have same := ih (t := .generic _) get res
          simpa [a,b] using atV.trans ((congrArg some same).trans atW.symm)
        rw [eq]

end Rust.Coverage.Symbolic
