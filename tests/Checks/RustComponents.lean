-- Local: Static proofs for nested references and conditional Rust MIR payloads.
import Checks.RustPlaces

namespace Tests.Rust.Components
set_option maxHeartbeats 3000000
open Rust.Borrow Rust.Borrow.Flow Rust.Borrow.Places _root_.Rust.Translation
open Tests.Rust.Places Miri.MIR
open Rattle.Language (Function local_types)
open Rattle.Typing (Side)

private def info : SourceInfo := ⟨⟨0⟩,0⟩

private def body (name : String) (ts : Array Rust.MIR.Ty) (locals : Array TyId)
    (value : Rvalue)
    : Rust.MIR.Function :=
  ⟨
    name,
    0,
    ts,
    ⟨
      .Runtime .Optimized,
      locals.size - 1,
      none,
      locals,
      #[⟨#[⟨info,.Assign ⟨0,#[]⟩ value⟩],⟨info,.Return⟩,false⟩]
    ⟩,
    #[]
  ⟩

def peel :=
  body "peel" #[.bool,.ref .Not 0,.ref .Not 1] #[1,2] (.Use (.Copy ⟨1,#[.Deref]⟩) .Yes)

def array :=
  body "ref_array" #[.bool,.ref .Not 0,.array 1 2] #[2,1,1]
    (.Aggregate (.Array 1) #[.Copy ⟨1,#[]⟩,.Copy ⟨2,#[]⟩])

def option (present : Bool) :=
  body (if present then "wrap_ref" else "no_ref")
    #[.bool,.ref .Not 0,.aggregate .option [1]] (if present then #[2,1] else #[2])
    (.Aggregate (.Adt 29 present.toNat #[.Type 1] none none)
      (if present then #[.Copy ⟨1,#[]⟩] else #[]))

def result :=
  body "ok_ref" #[.bool,.ref .Not 0,.aggregate .result [1,1]] #[2,1]
    (.Aggregate (.Adt 30 0 #[.Type 1,.Type 1] none none) #[.Copy ⟨1,#[]⟩])

private def src (mir : Rust.MIR.Function) :=
  borrowSource #[mir] 0 (fun _ _ => ⟨True,False⟩) (· < mir.body.argumentCount)

def Verified (mir : Rust.MIR.Function) :=
  ∃ f, lower mir = some f ∧ Rust.BorrowSafe (src mir) f

private def input (s : Slot) : Origin := ⟨some (.input s),[],true⟩

private theorem ready (e : Environment) (s : Slot) : Ready e (input s) :=
  ⟨rfl,fun _ h => nomatch h⟩

private theorem via {mir f} {s : Slot} (bound : s.1 < (Function.parameters f).length)
    (kind : (src mir).kind s = some false)
    : ViaSlot (src mir) (Flow.initial (src mir) f) s false := by
  refine ⟨input s,false,?_,ready _ _,Source.accessKind_of_kind kind,id⟩
  simp [Flow.initial,initialAt,bound,kind,input]

private theorem one {mir : Rust.MIR.Function} {f : Function} (r : Route) (n : Nat)
    (present : lower mir = some f)
    (arity : f.parameters.length = n)
    (graph : (src mir).accesses f 0 = some (r.events ++ [(n,⟨[],.move⟩)],[]))
    (routes : (src mir).routes 0 = some [(0,r)])
    (bounds : ∀ i u, (i,u) ∈ r.events ++ [(n,⟨[],.move⟩)] → i < (local_types f).length)
    (transfer : CanRoute (src mir) (Flow.initial (src mir) f) r)
    (escape
      : Flow.Allowed (src mir) f (Flow.update (Flow.initial (src mir) f) (.route r))
          (.giveBack n))
    (access
      : ∀ i,
          i < (local_types f).length
          → AcceptsFrom ((src mir).permissions i) (decide (i < n))
              (uses [.route r,.giveBack n] i))
    : Verified mir := by
  refine ⟨
    f,
    present,
    single [.route r,.giveBack n],
    single_checks ?_ ⟨joint_of_open rfl (transfer) CompatibleStorage.idle,escape,trivial⟩ ?_
  ⟩
  · refine ⟨fun i => i = 0,rfl,?_⟩
    rintro _ rfl
    refine ⟨_,[],rfl,graph,by simp,bounds,?_,routes,?_⟩
    · simp
    · rw [arity]; exact fun _ _ => rfl
  · rw [arity]
    exact access

private def inner : Route :=
  ⟨[⟨(0,[.behind]),false⟩],(1,[]),[((0,[.behind]),(1,[]))],[],[],[],none⟩

theorem peel_safe : Verified peel := by
  let f := {(lower peel).get (by decide +kernel) with parameters := [.non_null]}
  apply one (mir := peel) (f := f) inner 1 (by decide +kernel) rfl (by decide +kernel)
    (by decide +kernel)
  · intro i u h
    simp [inner,Route.events,Input.event] at h
    rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide +kernel
  · refine ⟨?_,.inl (by decide),.inl (by decide),?_,?_,by simp [inner]⟩
    · intro op mem
      obtain rfl := List.mem_singleton.mp mem
      refine ⟨⟨via (by decide +kernel) rfl,trivial⟩,?_⟩
      intro item h
      change item ∈ [((0,[.behind]),false)] at h
      obtain rfl := List.mem_singleton.mp h
      exact ⟨via (by decide +kernel) rfl,fun _ _ => rfl⟩
    · intro item h
      change item ∈ [((1,[]),false)] at h
      obtain rfl := List.mem_singleton.mp h
      exact ⟨_,.head _⟩
    · intro s d h
      simp [inner] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨⟨_,.head _,by decide⟩,by decide,input _,false,rfl,ready _ _,rfl,rfl,trivial,by simp⟩
  · refine ⟨rfl,?_⟩
    intro p m h
    cases p
    case cons => contradiction
    exact ⟨input (0,[.behind]),_,rfl,ready _ _,rfl,by decide +kernel,Nat.zero_lt_succ _,trivial⟩
  · intro i _
    match i with
    | 0 => exact ⟨⟨trivial,by intro h; contradiction⟩,initial_allowed _,trivial⟩
    | 1 => exact ⟨⟨trivial,fun _ => List.not_mem_nil⟩,initial_allowed _,trivial⟩
    | _ + 2 => trivial

private def somePath : Path := .right :: field 0

private theorem lookup_field {xs : List (Path × Bool)} {p : Path} {m : Bool}
    (h : xs.lookup p = some m)
    : (p,m) ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons item xs ih =>
      obtain ⟨q,k⟩ := item
      by_cases e : p = q
      · subst q
        simp [List.lookup] at h
        cases h; exact .head _
      · exact .tail _ (ih (by simpa [List.lookup,beq_eq_false_iff_ne.mpr e] using h))

-- A result constructed from one shared reference. Each inactive
-- alternative must actually occur under a sum on this destination.
private theorem inject (mir : Rust.MIR.Function) (p : Path) (rest : List Path)
    (present : (lower mir).isSome)
    (arity : mir.body.argumentCount = 1)
    (param : (src mir).reference 0 = some false)
    (arg : (src mir).fields 0 = [])
    (empty : (src mir).reference 1 = none)
    (fields : (src mir).fields 1 = (p,false) :: rest.map (·,false))
    (nonempty : p ≠ [])
    (inactive : ∀ q ∈ rest, q ≠ p ∧ (src mir).conditional (1,[]) (1,q) = true)
    (r : Route := ⟨[⟨(0,[]),false⟩],(1,[]),[((0,[]),(1,p))],[],rest.map (1,·),[],none⟩)
    (routeEq : r = ⟨[⟨(0,[]),false⟩],(1,[]),[((0,[]),(1,p))],[],rest.map (1,·),[],none⟩)
    (f : Function := (lower mir).get present)
    (lowered : lower mir = some f)
    (args : f.parameters.length = 1)
    (bound : 1 < (local_types f).length)
    (graph : (src mir).accesses f 0 = some (r.events ++ [(1,⟨[],.move⟩)],[]))
    (routes : (src mir).routes 0 = some [(0,r)])
    : Verified mir := by
  subst r
  have kind : (src mir).kind (1,p) = some false := by
    unfold Source.kind
    simp [nonempty,fields]
  have mem (q : Path) : (1,q) ∈ rest.map (fun p => ((1,p) : Slot)) ↔ q ∈ rest := by simp
  have missing : (1,p) ∉ rest.map (fun p => ((1,p) : Slot)) :=
    fun g => (inactive p ((mem p).mp g)).1 rfl
  apply one _ 1 lowered args graph routes
  · intro i u h
    simp [Route.events,Input.event] at h
    rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> omega
  · refine ⟨?_,.inl (by simp),.inl (by simp),?_,?_,by simp⟩
    · intro op h
      obtain rfl := List.mem_singleton.mp h
      rw [Moving,ite_eq_right (by decide)]
      unfold OperandOk
      rw [ite_eq_left (by simp [Source.contains,param])]
      refine ⟨trivial,?_⟩
      intro item h
      simp [Source.observed,Route.unread,Source.components,param,arg,Under] at h
      subst item
      exact ⟨via (by simp [args]) param,fun _ _ => rfl⟩
    · intro item h
      simp [Source.components,empty,fields,Under] at h

      rcases h with rfl | ⟨⟨q,hq,rfl⟩,_⟩
      · rw [ite_eq_right missing]
        exact ⟨_,.head _⟩
      · rw [ite_eq_left ((mem q).mpr hq)]
        exact (inactive q hq).2
    · intro s d h
      simp at h
      obtain ⟨rfl,rfl⟩ := h
      refine ⟨⟨_,.head _,by decide⟩,by simp [Under],input (0,[]),false,?_,ready _ _,param,kind,trivial,by simp⟩
      simp [Flow.initial,initialAt,args,Source.kind,param,input]
  · refine joint_of_open rfl (⟨args.symm,?_⟩) CompatibleStorage.idle
    intro q m h
    have hs : (q,m) ∈ (src mir).fields 1 := by
      cases q with
      | nil => change (src mir).reference 1 = _ at h; rw [empty] at h; contradiction
      | cons => exact lookup_field h
    rw [fields] at hs
    simp at hs
    rcases hs with ⟨rfl,rfl⟩ | ⟨q,hq,rfl,rfl⟩
    · rw [ite_eq_right (by simp [Flow.update,writeThrough,installedFrom,guard,failure,view,route,Flow.initial,initialAt,Environment.inactive])]
      refine ⟨
        input (0,[]),
        .input (0,[]),?_,
        ready _ _,
        rfl,
        by simp [Root.Within,args],?_,
        by
          simp [WithinRegion,Flow.update,writeThrough,installedFrom,guard,failure,view,
            route,Route.liveSources,joinedBounds,Route.otherInputs,transferBounds,Route.views,Flow.initial,initialAt]
          trivial
      ⟩
      · simp only [Flow.update,writeThrough,Flow.initial,replacedKeys.initial,Origin.rebind_empty,
          changedOwner.initial,refresh.unchanged]
        simp [installedFrom,guard,failure,view,route,Route.liveSources,
          routedOrigin.eq_map,joinedOrigin,Route.otherInputs,Origin.protect,
          initialAt,args,Source.kind,param,input]
      · change 0 < mir.body.argumentCount
        omega
    · obtain ⟨diff,optional⟩ := inactive q hq
      simp [Flow.update,writeThrough,installedFrom,guard,failure,view,route,Route.statics,
        Route.threads,Route.fresh, optional, Under,Ne.symm diff,hq]
  · intro i _
    match i with
    | 0 => exact ⟨⟨trivial,by intro h; contradiction⟩,initial_allowed _,trivial⟩
    | 1 => exact ⟨⟨trivial,fun _ => List.not_mem_nil⟩,initial_allowed _,trivial⟩
    | _ + 2 => trivial

theorem some_safe : Verified (option true) := by
  refine inject (option true) somePath [] (by decide +kernel) rfl rfl rfl rfl rfl
    (by decide) (by simp) (routeEq := rfl) (lowered := ?_) (args := ?_)
    (bound := ?_) (graph := ?_) (routes := ?_)
  all_goals decide +kernel

theorem ok_safe : Verified result := by
  refine inject result (field 0) [somePath] (by decide +kernel) rfl rfl rfl rfl rfl
    (by decide) ?_ (routeEq := rfl) (lowered := ?_) (args := ?_)
    (bound := ?_) (graph := ?_) (routes := ?_)
  · intro q mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨by decide,rfl⟩
  all_goals decide +kernel

private def empty : Route := ⟨[],(0,[]),[],[],[(0,somePath)],[],none⟩

-- There is no input lifetime to cite. The only result slot is absent.
theorem none_safe : Verified (option false) := by
  let f := {(lower (option false)).get (by decide +kernel) with parameters := []}
  apply one (mir := option false) (f := f) empty 0
    (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
  · intro i u h
    simp [empty,Route.events] at h
    rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide +kernel
  · refine ⟨by simp [empty],.inl (by decide),.inl (by decide),?_,by simp [empty],by simp [empty]⟩
    intro item h
    change item ∈ [((0,somePath),false)] at h
    obtain rfl := List.mem_singleton.mp h
    exact rfl
  · refine ⟨rfl,?_⟩
    intro p m h
    cases p
    case nil => contradiction
    rename_i d ds
    have eq := lookup_field (xs := [(somePath,false)]) (p := d::ds) (m := m) h
    obtain ⟨e,_⟩ := Prod.mk.inj (List.mem_singleton.mp eq)
    rw [e]
    exact rfl
  · intro i _
    match i with
    | 0 => exact ⟨⟨trivial,fun _ => List.not_mem_nil⟩,initial_allowed _,trivial⟩
    | _ + 1 => trivial

private def pair : Route :=
  ⟨
    [⟨(0,[]),false⟩,⟨(1,[]),false⟩],(2,[]),
    [((0,[]),(2,elementSlot 0)),((1,[]),(2,elementSlot 1))],[],[],[],
    none
  ⟩

theorem array_safe : Verified array := by
  let f := {(lower array).get (by decide +kernel) with parameters := [.non_null,.non_null]}
  apply one (mir := array) (f := f) pair 2 (by decide +kernel) rfl (by decide +kernel)
    (by decide +kernel)
  · intro i u h
    simp [pair,Route.events,Input.event] at h
    rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide +kernel
  · refine ⟨?_,.inl (by decide),.inl (by decide),?_,?_,by simp [pair]⟩
    · intro op h
      simp [pair] at h
      rcases h with rfl | rfl <;> refine ⟨trivial,?_⟩
      · intro item h
        change item ∈ [((0,[]),false)] at h
        obtain rfl := List.mem_singleton.mp h
        exact ⟨via (by decide +kernel) rfl,fun _ _ => rfl⟩
      · intro item h
        change item ∈ [((1,[]),false)] at h
        obtain rfl := List.mem_singleton.mp h
        exact ⟨via (by decide +kernel) rfl,fun _ _ => rfl⟩
    · intro item h
      change item ∈ [((2,elementSlot 0),false),((2,elementSlot 1),false)] at h
      simp at h
      rcases h with rfl | rfl
      · exact ⟨_,.head _⟩
      · exact ⟨_,.tail _ (.head _)⟩
    · intro s d h
      simp [pair] at h
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨⟨_,.head _,by decide⟩,by decide,input _,false,rfl,ready _ _,rfl,rfl,trivial,by simp⟩
      · exact ⟨⟨_,.tail _ (.head _),by decide⟩,by decide,input _,false,rfl,ready _ _,rfl,rfl,trivial,by simp⟩
  · refine ⟨rfl,?_⟩
    intro p m h
    cases p
    case nil => contradiction
    rename_i d ds
    have eq := lookup_field (xs := [(elementSlot 0,false),(elementSlot 1,false)])
      (p := d::ds) (m := m) h
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at eq
    rcases eq with ⟨e,_⟩ | ⟨e,_⟩ <;> rw [e]
    · exact ⟨input (0,[]),_,rfl,ready _ _,rfl,by decide +kernel,Nat.zero_lt_succ _,trivial⟩
    · exact ⟨input (1,[]),_,rfl,ready _ _,rfl,by decide +kernel,Nat.lt_succ_self 1,trivial⟩
  · intro i _
    match i with
    | 0 | 1 => exact ⟨⟨trivial,by intro h; contradiction⟩,initial_allowed _,trivial⟩
    | 2 => exact ⟨⟨trivial,fun _ => List.not_mem_nil⟩,initial_allowed _,trivial⟩
    | _ + 3 => trivial

-- A repeat evaluates its operand once. Both result components retain
-- the same shared origin, without a second source read.
def again :=
  body "again" #[.bool,.ref .Not 0,.array 1 2] #[2,1] (.Repeat (.Copy ⟨1,#[]⟩) 2)

private def repeated : Route :=
  ⟨
    [⟨(0,[]),false⟩],(1,[]),
    [((0,[]),(1,elementSlot 0)),((0,[]),(1,elementSlot 1))],[],[],[],
    none
  ⟩

theorem again_safe : Verified again := by
  let f := {(lower again).get (by decide +kernel) with parameters := [.non_null]}
  apply one (mir := again) (f := f) repeated 1 (by decide +kernel) rfl (by decide +kernel)
    (by decide +kernel)
  · intro i u h
    simp [repeated,Route.events,Input.event] at h
    rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide +kernel
  · refine ⟨?_,.inl (by decide),.inl (by decide),?_,?_,by simp [repeated]⟩
    · intro op h
      obtain rfl := List.mem_singleton.mp h
      refine ⟨trivial,?_⟩
      intro item h
      change item ∈ [((0,[]),false)] at h
      obtain rfl := List.mem_singleton.mp h
      exact ⟨via (by decide +kernel) rfl,fun _ _ => rfl⟩
    · intro item h
      change item ∈ [((1,elementSlot 0),false),((1,elementSlot 1),false)] at h
      simp at h
      rcases h with rfl | rfl
      · exact ⟨_,.head _⟩
      · exact ⟨_,.tail _ (.head _)⟩
    · intro s d h
      simp [repeated] at h
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        exact ⟨⟨_,.head _,by decide⟩,by decide,input _,false,rfl,ready _ _,rfl,rfl,trivial,by simp⟩
  · refine ⟨rfl,?_⟩
    intro p m h
    cases p
    case nil => contradiction
    rename_i d ds
    have eq := lookup_field (xs := [(elementSlot 0,false),(elementSlot 1,false)])
      (p := d::ds) (m := m) h
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at eq
    rcases eq with ⟨e,_⟩ | ⟨e,_⟩ <;> rw [e] <;>
      exact ⟨input (0,[]),_,rfl,ready _ _,rfl,by decide +kernel,Nat.zero_lt_succ _,trivial⟩
  · intro i _
    match i with
    | 0 => exact ⟨⟨trivial,by intro h; contradiction⟩,initial_allowed _,trivial⟩
    | 1 => exact ⟨⟨trivial,fun _ => List.not_mem_nil⟩,initial_allowed _,trivial⟩
    | _ + 2 => trivial

-- A pattern with a static index selects only the first origin.
def first :=
  body "first" #[.bool,.ref .Not 0,.array 1 2] #[1,2]
    (.Use (.Copy ⟨1,#[.ConstantIndex 0 2 false]⟩) .Yes)

-- A repetition count must agree with the destination type. A pattern
-- cannot prove a larger minimum length than the array actually has.
#guard
  let invalid := body "bad_repeat" again.types #[2,1] (.Repeat (.Copy ⟨1,#[]⟩) 3)
  !(Rust.translate #[invalid]).isOk

#guard
  let invalid :=
    body "bad_index" first.types #[1,2]
      (.Use (.Copy ⟨1,#[.ConstantIndex 1 3 false]⟩) .Yes)
  !(Rust.translate #[invalid]).isOk && (routesAt invalid {} 0).isNone

private def selected : Route :=
  ⟨[⟨(0,elementSlot 0),false⟩],(1,[]),[((0,elementSlot 0),(1,[]))],[],[],[],none⟩

theorem first_safe : Verified first := by
  let f := {(lower first).get (by decide +kernel) with parameters := [.generic 3]}
  apply one (mir := first) (f := f) selected 1 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  · intro i u h
    simp [selected,Route.events,Input.event] at h
    rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide +kernel
  · refine ⟨?_,.inl (by decide),.inl (by decide),?_,?_,by simp [selected]⟩
    · intro op mem
      obtain rfl := List.mem_singleton.mp mem
      refine ⟨trivial,?_⟩
      intro item h
      change item ∈ [((0,elementSlot 0),false)] at h
      obtain rfl := List.mem_singleton.mp h
      exact ⟨via (by decide +kernel) rfl,fun _ _ => rfl⟩
    · intro item h
      change item ∈ [((1,[]),false)] at h
      obtain rfl := List.mem_singleton.mp h
      exact ⟨_,.head _⟩
    · intro s d h
      simp [selected] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨⟨_,.head _,by decide⟩,by decide,input _,false,rfl,ready _ _,rfl,rfl,trivial,by simp⟩
  · refine ⟨by decide +kernel,?_⟩
    intro p m h
    cases p
    case cons => contradiction
    exact ⟨input (0,elementSlot 0),_,rfl,ready _ _,rfl,by decide +kernel,Nat.zero_lt_succ _,trivial⟩
  · intro i _
    match i with
    | 0 => exact ⟨⟨trivial,by intro h; contradiction⟩,initial_allowed _,trivial⟩
    | 1 => exact ⟨⟨trivial,fun _ => List.not_mem_nil⟩,initial_allowed _,trivial⟩
    | _ + 2 => trivial

-- A shared outer reference blocks mutation through an inner &mut.
private def outerShared := { peel with types := #[.bool,.ref .Mut 0,.ref .Not 1] }

example (env : Environment)
    : ¬ Through (src outerShared) env 0 true [] [.behind,.behind] := by
  rintro ⟨⟨_,m,_,_,kind,write⟩,_⟩
  have h := write rfl
  subst m
  contradiction

-- Borrowing the argument slot itself cannot justify returning &r.
example (env : Environment) : (originOf env ⟨0,2,1,[],false⟩).root = none := rfl

-- No value can be read out of a missing Some payload, even when the
-- environment contained a live origin there before assignment.
example (env : Environment)
    : ¬ ViaSlot (src (option false))
          (route env ⟨[],(0,[]),[],[],[(0,somePath)],[],none⟩) (0,somePath) false := by
  rintro ⟨_,_,h,_⟩
  contradiction

-- Moving a reference array checks both live elements and then consumes them.
example (f : Function) (arity : f.parameters.length = 2)
    : let env := route (Flow.initial (src array) f) pair
      Flow.Allowed (src array) f env (.read 2 [] true)
      ∧ ∀ i,
          ¬ ViaSlot (src array) (update env (.read 2 [] true)) (2,elementSlot i)
              false := by
  intro env
  refine ⟨
    ⟨trivial,?_⟩,
    fun i =>
      consumed (s := (2,[])) (t := (2,elementSlot i)) (env := env) ⟨rfl,List.nil_prefix⟩ _
  ⟩
  intro item h
  change item ∈ [((2,elementSlot 0),false),((2,elementSlot 1),false)] at h
  simp at h
  rcases h with rfl | rfl
  · refine ⟨⟨input (0,[]),false,?_,ready _ _,rfl,id⟩,by simp⟩
    change joinedOrigin (Flow.initial (src array) f) pair (0,[]) (2,elementSlot 0) = _
    rw [joinedOrigin,show pair.otherInputs (0,[]) (2,elementSlot 0) = [] by decide +kernel]
    simp [Flow.initial,initialAt,arity,input]; exact .inl (.inl rfl)
  · refine ⟨⟨input (1,[]),false,?_,ready _ _,rfl,id⟩,by simp⟩
    change joinedOrigin (Flow.initial (src array) f) pair (1,[]) (2,elementSlot 1) = _
    rw [joinedOrigin,show pair.otherInputs (1,[]) (2,elementSlot 1) = [] by decide +kernel]
    simp [Flow.initial,initialAt,arity,input]; exact .inl (.inl rfl)

end Tests.Rust.Components
