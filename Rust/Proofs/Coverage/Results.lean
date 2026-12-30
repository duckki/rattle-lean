-- Local: Propagate finite register values to Rattle switches.
module

public import Rust.Proofs.Coverage.Observations
public import Rust.Proofs.Coverage.Encoding
public import Rust.Logic.Typing.Storage.Linear
public import Rust.Proofs.Typing.Storage.Linear

@[expose] public section
namespace Rust.Coverage.Results
open Rattle Rattle.Language Rattle.Denotation Rattle.Sep.Statements Rust.References
open Rust.Storage.Linear Rust.Transfers

variable {D : Declarations} {F : Frame D} {q : State} {x i : Local}

/-- These expressions read just the selected local. Use Rattle's own
    evaluator on each possible input, including its target-dependent casts. -/
def source : Rvalue → Option Local
  | .operand (.copy i) | .unary _ _ (.copy i) | .cast _ _ (.copy i)
  | .truncating_cast _ _ (.copy i) | .saturating_cast _ _ (.copy i)
  | .intrinsic .addr [.copy i] | .variant_of (.copy i) | .extract (.copy i) _ _ => some i
  | _ => none

theorem depends {rv : Rvalue} {l : Locals} {w : Value}
    (one : source rv = some i) (eq : l i = some w) :
    evaluate (context_for F) (fun _ => some w) rv = evaluate (context_for F) l rv := by
  unfold source at one
  split at one <;> try contradiction
  all_goals
    cases Option.some.inj one
    simp only [evaluate,cast_by,read_as,Language.traverse,Denotation.read,eq]

def runIn (ctx : Context) (rv : Rvalue) (w : Value) : Option Value :=
  match evaluate ctx (fun _ => some w) rv with
  | some (.ret v) => some v
  | _ => none

abbrev run (F : Frame D) := runIn (context_for F)

/-- Follow a field equality only while its source is live. The
    search bound handles cyclic proposals without assuming acyclicity. -/
def resolveLink (q : State) : Nat → Local → Trail → Option Link
  | 0,i,path => q.links i path
  | fuel+1,i,path =>
    match q.links i path with
    | some (.same j trail) => if q.live j then resolveLink q fuel j trail else none
    | link => link

theorem resolveLink_sound {fuel path l ref} (facts : q.Facts l)
    (link : resolveLink q fuel i path = some ref) :
    ∃ j trail, q.links j trail = some ref ∧
      Storage.Linear.follow (l i) path = Storage.Linear.follow (l j) trail := by
  induction fuel generalizing i path with
  | zero => exact ⟨i,path,link,rfl⟩
  | succ fuel ih =>
    rw [resolveLink] at link
    split at link
    · next j trail eq =>
      split at link
      · next live =>
        rw [facts.same _ _ _ _ eq live]
        exact ih link
      · contradiction
    · exact ⟨i,path,link,rfl⟩

/-- A partial environment containing only independently proved values.
    A missing register blocks evaluation of an operation that reads it. -/
def fixed (q : State) : Locals := fun i =>
  match resolveLink q 8 i [] with
  | some (.number k n) => some (.int k (.pos n))
  | _ =>
    match q.possible i with
    | some [v] => some v
    | _ => none

theorem fixed_read_in {ctx : Context} {l : Locals} {op v} (facts : q.Facts l)
    (get : Denotation.read ctx (fixed q) op = some v) :
    Denotation.read ctx l op = some v := by
  cases op with
  | constant => exact get
  | copy i =>
    change fixed q i = some v at get
    change l i = some v
    unfold fixed at get
    split at get
    · next eq =>
      obtain ⟨_,_,value,same⟩ := resolveLink_sound facts eq
      exact same.trans ((facts.number _ _ _ _ value).trans get)
    · split at get <;> try contradiction
      next vs =>
        obtain ⟨_,w,mem,hit⟩ := facts.known _ _ vs
        simp at mem
        subst w
        exact hit.trans get

theorem fixed_read {l : Locals} {op v} (facts : q.Facts l)
    (get : Denotation.read (context_for F) (fixed q) op = some v) :
    Denotation.read (context_for F) l op = some v := fixed_read_in facts get

theorem fixed_fields {l : Locals} (facts : q.Facts l) {ops : List Operand} {vs : List Value}
    (read : Language.traverse (Denotation.read (context_for F) (fixed q)) ops = some vs) :
    Language.traverse (Denotation.read (context_for F) l) ops = some vs := by
  induction ops generalizing vs with
  | nil => exact read
  | cons op ops ih =>
    cases a : Denotation.read (context_for F) (fixed q) op with
    | none => simp [Language.traverse,a,Language.bind] at read
    | some v =>
      cases b : Language.traverse (Denotation.read (context_for F) (fixed q)) ops with
      | none => simp [Language.traverse,a,b,Language.bind] at read
      | some more =>
        simpa only [Language.traverse,fixed_read facts a,ih b,Language.bind] using
          (show some (v :: more) = some vs from by
            simpa only [Language.traverse,a,b,Language.bind] using read)

abbrev Exact (F : Frame D) (q : State) (rv : Rvalue) :=
  {v : Value // ∀ l, q.Facts l → evaluate (context_for F) l rv = gives v}

def closedValue (F : Frame D) (q : State) (rv : Rvalue)
    (same : ∀ l, evaluate (context_for F) l rv = evaluate (context_for F) (fixed q) rv) :
    Option (Exact F q rv) :=
  match eq : evaluate (context_for F) (fixed q) rv with
  | some (.ret v) => some ⟨v,fun l _ => (same l).trans eq⟩
  | _ => none

/-- A pure binary operation with two known inputs has the same result
    in every state satisfying the register facts. This calculation
    needs only the expression context, including the target width. -/
def exactBinary (ctx : Context) (q : State) (op : BinaryOp) (t : Ty) (left right : Operand) :
    Option {v : Value // ∀ l, q.Facts l → evaluate ctx l (.binary op t left right) = gives v} := do
  match a : Denotation.read ctx (fixed q) left, b : Denotation.read ctx (fixed q) right with
  | some _, some _ =>
    match eq : evaluate ctx (fixed q) (.binary op t left right) with
    | some (.ret v) =>
      return ⟨v,fun _ facts => by
        have l := fixed_read_in facts a
        have r := fixed_read_in facts b
        simpa only [evaluate,read_as,a,b,l,r,gives] using eq⟩
    | _ => none
  | _,_ => none

/-- Use the actual Rattle operation, including the target's width and
    overflow mode. An absent result or an effect cannot prove totality. -/
def exactValue (F : Frame D) (q : State) : (rv : Rvalue) → Option (Exact F q rv)
  | .binary op t left right => exactBinary (context_for F) q op t left right
  | .intrinsic (.wide op t) ops => do
    match inputs : Language.traverse (Denotation.read (context_for F) (fixed q)) ops,
        run : evaluate (context_for F) (fixed q) (.intrinsic (.wide op t) ops) with
    | some _,some (.ret v) =>
      return ⟨v,fun _ facts => by
        simpa only [evaluate,inputs,fixed_fields facts inputs,gives] using run⟩
    | _,_ => none
  | .construct ty k ops => do
    match shape : concrete (context_for F) ty,
        read : Language.traverse (Denotation.read (context_for F) (fixed q)) ops with
    | some c,some vs =>
      return ⟨.aggregate c k (to_values vs), fun _ facts => by
        rw [evaluate,shape,fixed_fields facts read]
        rfl⟩
    | _,_ => none
  | .const_value i => closedValue F q (.const_value i) (fun _ => rfl)
  | .size_of t => closedValue F q (.size_of t) (fun _ => rfl)
  | .align_of t => closedValue F q (.align_of t) (fun _ => rfl)
  | _ => none

theorem propagated {rv ops params vs}
    (shape : pureOperands rv = some ops) (one : source rv = some i)
    (vals : q.possible i = some vs) :
    Predicts F q x (.assign x rv) ops params (some (vs.filterMap (run F rv))) := by
  intro l _ v known _ _ result
  obtain ⟨_,w,mem,get⟩ := known.known i vs vals
  apply List.mem_filterMap.mpr
  refine ⟨w,mem,?_⟩
  unfold run runIn
  rw [depends one get,result rv rfl shape]
  rfl

/-- A constant's evaluation is independent of the current registers. -/
theorem literal {t n params v}
    (value : run F (.operand (.constant t n)) .unit = some v) :
    Predicts F q x (.assign x (.operand (.constant t n))) [.constant t n] params (some [v]) := by
  intro l vs w _ _ _ result
  have actual : run F (.operand (.constant t n)) .unit = some w := by
    unfold run runIn
    have same : evaluate (context_for F) (fun _ => some .unit) (.operand (.constant t n)) =
        evaluate (context_for F) l (.operand (.constant t n)) := rfl
    rw [same,result _ rfl rfl]
    rfl
  cases Option.some.inj (value.symm.trans actual)
  exact .head _

theorem indicesOf {parent s}
    (rep : layout_of D parent = some (aggregate_layout D.target parent s)) :
    Predicts F q x (.assign x (.variant_of (.copy i))) [.copy i] [parent]
      (some (indices s.variants.length)) := by
  intro l vs v _ read typed result
  obtain ⟨k,bound,value⟩ := Observations.tagResult rep read typed
  rw [result _ rfl rfl] at value
  cases Option.some.inj value
  exact List.mem_map.mpr ⟨k,List.mem_range.mpr bound,rfl⟩

/-- A constructor with a provably empty field cannot supply a tag.
    In particular a reporting call with an uninhabited normal result
    can only take the unwind branch. -/
def tags (D : Declarations) (variants : List (List Concrete)) :=
  ((List.range variants.length).filter fun k =>
    !Encoding.emptyPayload D variants k).map fun k => Value.int .u32 (.pos k)

theorem possibleTags {parent variants}
    (types : variants_of D parent = some variants)
    (compatible : Encoding.compatible D parent variants) :
    Predicts F q x (.assign x (.variant_of (.copy i))) [.copy i] [parent]
      (some (tags D variants)) := by
  intro l vs v _ read typed result
  cases typed with
  | @cons _ w _ _ valid rest =>
    cases rest
    obtain ⟨k,fields,payload,rfl,hit,elements⟩ := Encoding.decode types compatible valid
    cases atLocal : l i <;> simp [Language.traverse,Denotation.read,atLocal,Language.bind] at read
    rw [read] at atLocal
    have tag := result _ rfl rfl
    simp [evaluate,Denotation.read,atLocal,Language.bind] at tag
    cases Option.some.inj tag
    apply List.mem_map.mpr
    refine ⟨k,List.mem_filter.mpr ⟨List.mem_range.mpr (List.getElem?_eq_some_iff.mp hit).choose,?_⟩,rfl⟩
    cases bad : Encoding.emptyPayload D variants k
    · rfl
    simp only [Encoding.emptyPayload,hit,Option.any_some,List.any_eq_true,Bool.and_eq_true,
      Option.isSome_iff_exists] at bad
    exact (Encoding.emptyField_absurd elements Encoding.empty_sound bad).elim

/-- Keep only selector values agreeing with a known constructor.
    The full set of encodable tags remains available for an unknown
    value. Apply this after computing the type's possible variants. -/
def restrictTags (q : State) (i : Local) (vs : List Value) : List Value :=
  match q.links i [] with
  | some (.variant bits) => vs.filter fun v => as_bits v == some bits
  | _ => vs

theorem restrictTags_sound {parent vs}
    (ok : Predicts F q x (.assign x (.variant_of (.copy i))) [.copy i] [parent] (some vs)) :
    Predicts F q x (.assign x (.variant_of (.copy i))) [.copy i] [parent]
      (some (restrictTags q i vs)) := by
  intro l args v facts read typed result
  have prior := ok l args v facts read typed result
  unfold restrictTags
  split
  · rename_i bits h
    obtain ⟨_,k,_,atLocal,eq⟩ := facts.selected i _ h
    have tag := result _ rfl rfl
    simp [evaluate,Denotation.read,atLocal,Language.bind,gives] at tag
    refine List.mem_filter.mpr ⟨prior,?_⟩
    simp [← tag,as_bits,eq]
  · exact prior

abbrev Prediction (F : Frame D) (q : State) (x : Local) (stmt : Statement)
    (ops : List Operand) (params : List Concrete) :=
  Σ out, PLift (Predicts F q x stmt ops params out)

def tag (F : Frame D) (q : State) (x : Local) :
    (stmt : Statement) → (ops : List Operand) → (params : List Concrete) →
    Option (Prediction F q x stmt ops params)
  | .assign dst (.variant_of (.copy i)),[.copy j],[parent] => do
    if ok : dst = x ∧ i = j ∧ Layouts.plain D parent = true then
      match types : variants_of D parent with
      | some vs =>
        if valid : Encoding.compatible D parent vs = true then
          return ⟨some (restrictTags q i (tags D vs)),⟨by
            obtain ⟨rfl,rfl,_⟩ := ok
            exact restrictTags_sound (possibleTags types valid)⟩⟩
      | none => pure ()
      match shape : shape_of D parent with
      | some s =>
        if small : leb s.size (max_type_size D.target) then
          return ⟨some (restrictTags q i (indices s.variants.length)),⟨by
            obtain ⟨rfl,rfl,plain⟩ := ok
            exact restrictTags_sound (indicesOf (Layouts.representation plain shape (by simp [if_small,only_if,small])))⟩⟩
        else none
      | none => none
    else none
  | _,_,_ => none

/-- Compute a finite overapproximation from both operands. Dependencies
    between them can add possibilities, but cannot remove a real result. -/
def runPair (F : Frame D) (op : BinaryOp) (t : Ty) (i j : Local) (a b : Value) :
    Option Value :=
  let l : Locals := fun k => if k = i then some a else some b
  match evaluate (context_for F) l (.binary op t (.copy i) (.copy j)) with
  | some (.ret v) => some v
  | _ => none

theorem paired {op t i j us vs params}
    (left : q.possible i = some us) (right : q.possible j = some vs) :
    Predicts F q x (.assign x (.binary op t (.copy i) (.copy j))) [.copy i,.copy j] params
      (some (us.flatMap fun a => vs.filterMap (runPair F op t i j a))) := by
  intro l _ v known _ _ result
  obtain ⟨_,a,ha,ea⟩ := known.known i us left
  obtain ⟨_,b,hb,eb⟩ := known.known j vs right
  refine List.mem_flatMap.mpr ⟨a,ha,List.mem_filterMap.mpr ⟨b,hb,?_⟩⟩
  let w : Locals := fun k => if k = i then some a else some b
  have e₁ : w i = l i := by simp [w,ea]
  have e₂ : w j = l j := by
    by_cases eq : j = i
    · rw [eq,e₁]
    · simp [w,eq,eb]
  have same : evaluate (context_for F) w (.binary op t (.copy i) (.copy j)) =
      evaluate (context_for F) l (.binary op t (.copy i) (.copy j)) := by
    simp only [evaluate,read_as,Denotation.read,e₁,e₂]
  unfold runPair
  dsimp only
  rw [show (fun k => if k = i then some a else some b) = w from rfl,same,result _ rfl rfl]
  rfl

def binary (F : Frame D) (q : State) (x : Local) :
    (stmt : Statement) → (ops : List Operand) → (params : List Concrete) →
    Option (Prediction F q x stmt ops params)
  | .assign dst (.binary op t (.copy i) (.copy j)),[.copy m,.copy n],_ => do
    match left : q.possible i, right : q.possible j with
    | some us,some vs =>
      if eq : dst = x ∧ i = m ∧ j = n ∧ us.length * vs.length ≤ 512 then
        return ⟨some (us.flatMap fun a => vs.filterMap (runPair F op t i j a)),⟨by
          obtain ⟨rfl,rfl,rfl,_⟩ := eq
          exact paired left right⟩⟩
      else none
    | _,_ => none
  | _,_,_ => none

def below (k : IntTy) (bound : Nat) : List Value :=
  (List.range bound).map fun n => .int k (.pos n)

def comparisonCases (x i : Local) (k : IntTy) (n : Nat) : List Refinements :=
  [[.values x [.bool true],.values i (below k n)],[.values x [.bool false]]]

theorem lessThan {ty y k n} (live : q.live i = true) (ne : i ≠ x)
    (unsigned : is_signed k = false) (t : concrete (context_for F) ty = some (.scalar (.int k)))
    (bound : Denotation.read (context_for F) (fixed q) y = some (.int k (.pos n))) :
    Classifies F q x (.assign x (.binary .lt ty (.copy i) y)) [.copy i,y]
      [.scalar (.int k),.scalar (.int k)] (comparisonCases x i k n) := by
  intro l vs v facts reads types result
  have hy := fixed_read facts bound
  have ev := result _ rfl rfl
  cases types with
  | cons first rest =>
    cases rest with
    | cons second done =>
      cases done
      obtain ⟨a,rfl⟩ := integer_input first
      cases hx : Denotation.read (context_for F) l (.copy i) <;>
        simp [Language.traverse,hx,hy,Language.bind] at reads
      obtain ⟨rfl,rfl⟩ := reads
      cases a with
      | negsuc a =>
        have ok := integer_typed_iff.mp first
        simp [fits,min_value,unsigned,Integers.leb_ℤ,Integers.positive_part,
          Integers.negative_part,leb,Nat.ble_eq] at ok
      | pos a =>
        have eq : eqb_IntTy k k = true := by cases k <;> rfl
        simp [evaluate,read_as,hx,hy,(has_type_iff t).mpr first,only_if,Language.bind,
          binary_value,eq,int_binary,comparison,gives,Integers.ltb_ℤ,Integers.positive_part,
          Integers.negative_part,ltb,binary_mode,gives_in] at ev
        subst v
        change l i = some _ at hx
        by_cases lt : a < n
        · refine ⟨_,.head _,?_⟩
          have member : Value.int k (.pos a) ∈ below k n :=
            List.mem_map.mpr ⟨a,List.mem_range.mpr lt,rfl⟩
          simp [Observed,Refinement.holds,enable,Denotation.update,eqb,ne,hx,live,lt,member,Nat.blt_eq]
        · have no : a.blt n = false := Bool.eq_false_iff.mpr (by simpa [Nat.blt_eq] using lt)
          exact ⟨_,.tail _ (.head _),by simp [Observed,Refinement.holds,enable,Denotation.update,eqb,no]⟩

/-- Only branch on a comparison when it can usefully restrict a
    previously unknown input. The bound is read from the register facts. -/
def classify (F : Frame D) (q : State) (x : Local) :
    (stmt : Statement) → (ops : List Operand) → (params : List Concrete) →
    Option (Σ groups, PLift (Classifies F q x stmt ops params groups))
  | .assign dst (.binary .lt ty (.copy i) y),ops,params => do
    guard (q.possible i).isNone
    match read : Denotation.read (context_for F) (fixed q) y with
    | some (.int k (.pos n)) =>
      if ok : dst = x ∧ ops = [.copy i,y] ∧ params = [.scalar (.int k),.scalar (.int k)] ∧
          is_signed k = false ∧ concrete (context_for F) ty = some (.scalar (.int k)) ∧
          q.live i = true ∧ i ≠ x ∧ n ≤ 64 then
        return ⟨comparisonCases x i k n,⟨by
          obtain ⟨rfl,rfl,rfl,unsigned,ty,live,ne,_⟩ := ok
          exact lessThan live ne unsigned ty read⟩⟩
      else none
    | _ => none
  | _,_,_ => none

/-- The unsigned remainder has a small domain even when its dividend
    ranges over the full machine word. Definedness of the operation
    is a separate premise of the computation rule. -/
theorem remainder {op ty y k m n} (unsigned : is_signed k = false)
    (t : concrete (context_for F) ty = some (.scalar (.int k)))
    (divisor : Denotation.read (context_for F) (fixed q) y = some (.int k (.pos n)))
    (positive : 0 < n) :
    Predicts F q x (.assign x (.binary (.rem m) ty op y)) [op,y]
      [.scalar (.int k),.scalar (.int k)] (some (below k n)) := by
  intro l vs v facts reads types result
  have hy := fixed_read facts divisor
  have ev := result _ rfl rfl
  cases types with
  | cons first rest =>
    cases rest with
    | cons second done =>
      cases done
      obtain ⟨a,rfl⟩ := integer_input first
      cases hx : Denotation.read (context_for F) l op <;>
        simp [Language.traverse,hx,hy,Language.bind] at reads
      obtain ⟨rfl,rfl⟩ := reads
      cases a with
      | negsuc a =>
        have ok := integer_typed_iff.mp first
        simp [fits,min_value,unsigned,Integers.leb_ℤ,Integers.positive_part,
          Integers.negative_part,leb,Nat.ble_eq] at ok
      | pos a =>
        have eq : eqb_IntTy k k = true := by cases k <;> rfl
        cases quot : quotient m k (.pos a) (.pos n) <;>
          simp [evaluate,read_as,hx,hy,(has_type_iff t).mpr first,only_if,Language.bind,
            binary_value,eq,int_binary,quot,gives] at ev
        cases m <;> simp [binary_mode,gives_in,with_bits,gives] at ev <;> subst v
        all_goals exact List.mem_map.mpr ⟨a % n,List.mem_range.mpr (Nat.mod_lt _ positive),rfl⟩

def residue (F : Frame D) (q : State) (x : Local) :
    (stmt : Statement) → (ops : List Operand) → (params : List Concrete) →
    Option (Prediction F q x stmt ops params)
  | .assign dst (.binary (.rem m) t op y),ops,params => do
    match read : Denotation.read (context_for F) (fixed q) y with
    | some (.int k (.pos n)) =>
      if ok : dst = x ∧ ops = [op,y] ∧ params = [.scalar (.int k),.scalar (.int k)] ∧
          is_signed k = false ∧ concrete (context_for F) t = some (.scalar (.int k)) ∧ 0 < n ∧ n ≤ 64 then
        return ⟨some (below k n),⟨by
          obtain ⟨rfl,rfl,rfl,unsigned,ty,pos,_⟩ := ok
          exact remainder unsigned ty read pos⟩⟩
      else none
    | _ => none
  | _,_,_ => none

def infer (F : Frame D) (q : State) (x : Local) (stmt : Statement)
    (ops : List Operand) (params : List Concrete) : Prediction F q x stmt ops params := Id.run do
  if let some result := tag F q x stmt ops params then return result
  if let some result := binary F q x stmt ops params then return result
  match what : stmt with
  | .assign dst rv =>
    if h : dst = x ∧ pureOperands rv = some ops then
      if let some ⟨v,value⟩ := exactValue F q rv then
        return ⟨some [v],⟨by
          obtain ⟨rfl,shape⟩ := h
          rw [what]
          intro l _ w facts _ _ result
          have eq := (value l facts).symm.trans (result rv rfl shape)
          simp [gives] at eq
          subst w
          exact List.mem_singleton_self _⟩⟩
      match one : source rv with
      | some i =>
        match vals : q.possible i with
        | some vs =>
          return ⟨some (vs.filterMap (run F rv)),⟨by
            obtain ⟨rfl,shape⟩ := h
            rw [what]
            exact propagated shape one vals⟩⟩
        | none => pure ()
      | none =>
        match kind : rv with
        | .operand (.constant t n) =>
          match value : run F (.operand (.constant t n)) .unit with
          | some v =>
            return ⟨some [v],⟨by
              obtain ⟨rfl,shape⟩ := h
              subst rv
              cases Option.some.inj shape
              rw [what]
              exact literal value⟩⟩
          | none => pure ()
        | _ => pure ()
  | _ => pure ()
  if let some result := residue F q x stmt ops params then return result
  return ⟨none,⟨.unknown⟩⟩

end Rust.Coverage.Results
