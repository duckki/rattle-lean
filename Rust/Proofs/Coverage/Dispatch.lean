-- Local: Reflect register dispatch loops against their projected graph.
module

public import Rust.Proofs.Coverage.Expressions

@[expose] public section
namespace Rust.Coverage
open Rattle.Language Rattle.Sep.Statements
open Rust.Borrow Rust.Borrow.Places Rust.Borrow.Flow Rust.References Rust.Transfers

variable {D : Declarations} {F : Frame D} {s : Source} {f : Function}
  {args : RegisterTypes} {pc count : Nat} {next : List Nat}

def unchanged (_ : Nat) (starts : Locations) := starts = initialLocations

/-- A finite lookup must justify every signature against the register boundary. -/
structure DirectCalls (args : RegisterTypes) where
  signature : Nat → Option (List Concrete × Concrete)
  declared : ∀ i ps c, signature i = some (ps,c) → args.calls ⟨i,[]⟩ ps c

def DirectCalls.none (args : RegisterTypes) : DirectCalls args :=
  ⟨fun _ => Option.none,by intros; contradiction⟩

def withCalls (args : RegisterTypes) (sig : Nat → Option (List Concrete × Concrete)) :=
  {
    args with
      calls :=
        fun callee ps c =>
          callee.generic_args = [] ∧ sig callee.id = some (ps,c)
  }

def signatures (args : RegisterTypes) (sig : Nat → Option (List Concrete × Concrete))
    : DirectCalls (withCalls args sig) :=
  ⟨sig,fun _ _ _ h => ⟨rfl,h⟩⟩

structure CheckedCall (F : Frame D) (f : Function) (s : Source) (args : RegisterTypes)
    (dst id : Nat) (ops : List Operand) (raw : List Event) where
  rest : List Event
  sound
    : ∀ {edge starts tail},
        Operations F f s args edge starts (rest.map Sum.inl) tail
        → Operations F f s args edge starts (raw.map Sum.inl)
            (.seq (.call dst (.function id []) ops) tail)

def checkCall (frame : Frame D) (fn : Function) (src : Source) {params : RegisterTypes}
    (calls : DirectCalls params) (dst id : Nat) (ops : List Operand) (raw : List Event)
    : Option (CheckedCall frame fn src params dst id ops raw) := do
  match h : calls.signature id with
  | none => none
  | some (ps,c) =>
      let parsed ← parse frame fn ps ops raw
      let rest := parsed.rest.tail
      if ok : parsed.rest = (dst,⟨[],.write⟩) :: rest
              ∧ local_type frame dst = some c
              ∧ src.reference dst = none then
        return ⟨
          rest,
          by
            intro edge starts tail more
            rw [parsed.shape,ok.1,List.map_append]
            exact .call rfl (fun _ => rfl) (fun _ => rfl)
              (calls.declared id ps c h) parsed.typed ok.2.1 ok.2.2 more
        ⟩
      else
        none

/-- Only the current arm consumes fuel. Edges are checked against the
    incoming invariant, including jumps back into the same arm. -/
def armOK (frame : Frame D) (src : Source) (fn : Function) (params : RegisterTypes)
    (calls : DirectCalls params) (count pc : Nat) (next : List Nat)
    : Nat → List Event → Body → Bool
  | 0,_,_ => false
  | fuel + 1,xs,b =>
      match xs,b with
      | [], .seq (.assign k (.operand (.constant (.int .u32) n))) .skip =>
          decide
            (k = pc
              ∧ n < 2 ^ 32
              ∧ local_type frame k = some (.scalar (.int .u32))
              ∧ src.reference k = none
              ∧ ∃ j ∈ next, src.arm j = n ∧ src.arm j < count)
      | (i,⟨[],a⟩) :: rest, .seq (.cond (.copy k) yes no) .skip =>
          decide
            (i = k
              ∧ (a = .copy ∨ a = .move)
              ∧ k < (local_types fn).length
              ∧ local_type frame k = some (.scalar .bool))
          && armOK frame src fn params calls count pc next fuel rest yes
          && armOK frame src fn params calls count pc next fuel rest no
      | (i,⟨[],.write⟩) :: rest, .seq (.assign k (.operand (.constant ty n))) tail =>
          (local_type frame k).any
            fun c =>
              decide (i = k ∧ src.reference k = none)
              && constantOK frame c ty n
              && armOK frame src fn params calls count pc next fuel rest tail
      | (i,⟨[],a⟩) :: (j,⟨[],.write⟩) :: rest,
        .seq (.assign dst (.operand (.copy k))) tail =>
          (local_type frame k).any
            fun c =>
              decide
                (i = k
                  ∧ j = dst
                  ∧ (a = .copy ∨ a = .move)
                  ∧ k < (local_types fn).length
                  ∧ local_type frame dst = some c
                  ∧ src.reference dst = none)
              && armOK frame src fn params calls count pc next fuel rest tail
      | (i,⟨[.behind],.copy⟩) :: (j,⟨[],.write⟩) :: rest,
        .seq (.assign t (.load (.deref (.copy k) ty)))
          (.seq (.assign dst (.operand (.copy tmp))) tail) =>
          (Rattle.Denotation.concrete (context_for frame) ty).any
            fun c =>
              (layout_of D c).isSome
              && decide
                  (i = k
                    ∧ j = dst
                    ∧ t = tmp
                    ∧ local_type frame k = some (.scalar .non_null)
                    ∧ (params.cellsAt (initialLocations k).1).any
                        (fun x => decide (x = ((initialLocations k).2,c)))
                      = true)
              && decide
                  (local_type frame t = some c
                    ∧ local_type frame dst = some c
                    ∧ src.reference t = none
                    ∧ src.reference dst = none)
              && armOK frame src fn params calls count pc next fuel rest tail
      | raw,.seq (.call dst (.function id []) ops) tail =>
          (checkCall frame fn src calls dst id ops raw).any
            fun step =>
              armOK frame src fn params calls count pc next fuel step.rest tail
      | raw,.seq (.assign dst rv) tail =>
          checkRegisters frame src fn params initialLocations (raw.map Sum.inl) b
          || (compute frame fn src dst rv raw).any
              fun step =>
                armOK frame src fn params calls count pc next fuel step.rest tail
      | _,_ => checkRegisters frame src fn params initialLocations (xs.map Sum.inl) b

theorem any_witness {α} {o : Option α} {p : α → Bool} (ok : o.any p)
    : ∃ a, p a = true := by
  cases o with
  | none => contradiction
  | some a => exact ⟨a,ok⟩

theorem armOK_sound {calls : DirectCalls args} {fuel raw b edge}
    (transfer
      : ∀ starts k n, edgeTo s count pc unchanged next starts k n → edge starts k n)
    (ok : armOK F s f args calls count pc next fuel raw b)
    : Operations F f s args edge initialLocations (raw.map Sum.inl) b := by
  induction fuel generalizing raw b with
  | zero => contradiction
  | succ fuel ih =>
      unfold armOK at ok
      split at ok
      · simp only [decide_eq_true_eq] at ok
        obtain ⟨rfl,lt,slot,plain,j,mem,eq,small⟩ := ok
        exact .jump slot plain lt (transfer _ _ _ ⟨rfl,j,mem,eq,small,rfl⟩)
      · simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
        obtain ⟨⟨⟨rfl,(rfl|rfl),lt,ty⟩,yes⟩,no⟩ := ok
        · exact .branch (.register (move := false) lt ty) (ih yes) (ih no)
        · exact .branch (.register (move := true) lt ty) (ih yes) (ih no)
      · rename_i i rest k ty n tail
        cases h : local_type F k with
        | none => simp [h] at ok
        | some c =>
            simp only [h,Option.any,Bool.and_eq_true,decide_eq_true_eq] at ok
            obtain ⟨⟨⟨rfl,plain⟩,value⟩,more⟩ := ok
            exact .assign (constantOK_sound value) h plain (ih more)
      · rename_i i a j rest dst k tail
        cases h : local_type F k with
        | none => simp [h] at ok
        | some c =>
            simp only [h,Option.any,Bool.and_eq_true,decide_eq_true_eq] at ok
            obtain ⟨⟨rfl,rfl,(rfl|rfl),lt,ty,plain⟩,more⟩ := ok
            · exact .assign (.register (move := false) lt h) ty plain (ih more)
            · exact .assign (.register (move := true) lt h) ty plain (ih more)
      · rename_i i j rest t k ty dst tmp tail
        cases h : Rattle.Denotation.concrete (context_for F) ty with
        | none => simp [h] at ok
        | some c =>
            simp only [h,Option.any,Bool.and_eq_true,decide_eq_true_eq] at ok
            obtain ⟨⟨⟨layout,rfl,rfl,rfl,ptr,member⟩,temp,out,st,sj⟩,more⟩ := ok
            have valid : HasLayout D c := by
              obtain ⟨l,eq⟩ := Option.isSome_iff_exists.mp layout
              simp [HasLayout,layout_for,eq]
            exact .load (.base h) ptr
              (by simpa [List.any_eq_true] using member) valid temp out st sj
              (ih more)
      · obtain ⟨step,more⟩ := any_witness ok
        exact step.sound (ih more)
      · rw [Bool.or_eq_true] at ok
        rcases ok with reg | expr
        · exact checkRegisters_sound reg
        · obtain ⟨step,more⟩ := any_witness expr
          exact step.sound (ih more)
      · exact checkRegisters_sound ok

def checkStraight (frame : Frame D) (src : Source) (fn : Function)
    (params : RegisterTypes) :=
  rootsMatch frame src fn params
  && (src.accesses fn 0).any
      fun (events,next) =>
        next.isEmpty
        && src.routes 0 == some []
        && armOK frame src fn params (.none _) 0 0 [] (events.length + 2) events fn.body

theorem straight_sound (ok : checkStraight F s f args)
    : WellTyped F s f (.registers args) := by
  unfold checkStraight at ok
  cases h : s.accesses f 0 with
  | none => simp [h] at ok
  | some pair =>
      obtain ⟨events,next⟩ := pair
      simp [h] at ok
      obtain ⟨roots,⟨rfl,table⟩,arm⟩ := ok
      refine .direct (rootsMatch_sound roots) h table ?_
      exact armOK_sound (fun _ _ _ e => by simp [edgeTo] at e) arm

def control (fn : Function) : Option (Nat × Arms) :=
  match fn.body with
  | .seq (.assign pc _) (.seq (.loop (.seq (.switch _ arms) _)) _) => some (pc,arms)
  | _ => none

abbrev RowCheck := Nat → Nat → List Event → List Nat → Body → Bool

def verifyDispatch (frame : Frame D) (src : Source) (fn : Function)
    (params : RegisterTypes) (count : Nat) (check : RowCheck) :=
  (control fn).any
    fun (pc,arms) =>
      rootsMatch frame src fn params
      && decide
          (fn.body = (toBlock pc 0 ⨾ .loop (dispatch pc arms) ⨾ .skip)
            ∧ 0 < count
            ∧ src.arm 0 = 0
            ∧ local_type frame pc = some (.scalar (.int .u32))
            ∧ src.reference pc = none)
      && (List.range count).all
          fun j =>
            (src.accesses fn j).any
              fun (events,next) =>
                next.all (· < count) && check j pc events next (blockAt (src.arm j) arms)

theorem verifyDispatch_sound {check : RowCheck} {invariant : Nat → Locations → Prop}
    (entry : invariant 0 initialLocations)
    (sound
      : ∀ j pc raw next b starts,
          invariant j starts
          → check j pc raw next b
          → ∃ table,
              s.routes j = some table
              ∧ Arm F f s args count pc invariant next starts (actions 0 raw table) b)
    (ok : verifyDispatch F s f args count check)
    : WellTyped F s f (.registers args) := by
  unfold verifyDispatch at ok
  cases h : control f with
  | none => simp [h] at ok
  | some pair =>
      obtain ⟨pc,arms⟩ := pair
      simp only [h,Option.any,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
        List.mem_range] at ok
      obtain ⟨⟨roots,body,pos,first,slot,plain⟩,rows⟩ := ok
      have atRow {j prior} (reach : Reaches (s.accesses f) j prior) : j < count := by
        induction reach with
        | entry => exact pos
        | edge _ row mem ih =>
            have valid := rows _ ih
            simp [row] at valid
            exact valid.1 _ mem
      refine .dispatch (offsets := invariant) (rootsMatch_sound roots) body pos first
        entry slot plain ?_
      intro j prior events next starts _ reach row eq
      have valid := rows _ (atRow reach)
      simp [row] at valid
      exact sound _ _ _ _ _ _ eq valid.2

def checkDispatch (frame : Frame D) (src : Source) (fn : Function)
    (params : RegisterTypes) (count : Nat) (calls : DirectCalls params := .none _) :=
  verifyDispatch frame src fn params count
    fun j pc events next body =>
      src.routes j == some []
      && armOK frame src fn params calls count pc next (events.length + 2) events body

theorem dispatchWithCalls_sound {calls : DirectCalls args}
    (ok : checkDispatch F s f args count calls)
    : WellTyped F s f (.registers args) := by
  refine verifyDispatch_sound (invariant := unchanged) rfl ?_ ok
  intro j pc raw next b starts eq valid
  change starts = initialLocations at eq
  subst starts
  simp only [Bool.and_eq_true,beq_iff_eq] at valid
  exact ⟨[],valid.1,.ordinary (armOK_sound (fun _ _ _ => id) valid.2)⟩

theorem dispatch_sound (ok : checkDispatch F s f args count)
    : WellTyped F s f (.registers args) :=
  dispatchWithCalls_sound ok

end Rust.Coverage

macro "rust_dispatch" n:term : tactic =>
  `(tactic| exact Rust.Coverage.dispatch_sound (count := $n) (by decide +kernel))

macro "rust_straight" : tactic =>
  `(tactic| exact Rust.Coverage.straight_sound (by decide +kernel))
