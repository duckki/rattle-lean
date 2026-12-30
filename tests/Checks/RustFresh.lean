-- Local: Fresh references in Rust 1.100.1 and ownership through a Rattle allocation call.
import Rust.Proofs.Coverage.Rebinding
import Rust.Proofs.Compatibility.Instructions.Ownership
import Rust.Proofs.Compatibility.RuntimeEntry

namespace Tests.Rust.Fresh
open Rust.Borrow Rust.Borrow.Flow Rust.Borrow.Places Rust.Coverage
open Rust.Translation Miri.MIR

private def block (t : TerminatorKind) : BasicBlock :=
  ⟨#[],⟨⟨⟨0⟩,0⟩,t⟩,false⟩

private def call (ty : Nat) (arg : Operand) (dst next : Nat) : BasicBlock :=
  block
    (.Call (.Constant ⟨⟨0⟩,none,.Val .ZeroSized ty⟩) #[⟨⟨0⟩,arg⟩] ⟨dst,#[]⟩
      (some next) .Continue .Normal ⟨0⟩)

def leak (arg : Operand) : Rust.MIR.Function :=
  ⟨
    "leak",
    0,
    #[.int .u8,.ref .Mut 0,.boxed 0,.fnDef (.boxNew 0),.fnDef (.storage "leak" 0)],
    ⟨
      .Runtime .Optimized,
      0,
      none,
      #[1,2],
      #[
        call 3 (.Constant ⟨⟨0⟩,none,.Val (.Scalar (.Int 0 1)) 0⟩) 1 1,
        call 4 arg 0 2,
        block .Return
      ]
    ⟩,
    #[]
  ⟩

def crate := #[leak (.Move ⟨1,#[]⟩)]

def facts (_ : Nat) : BorrowEvidence where
  permissions _ _ := ⟨False,False⟩
  outlives _ := False
  info := {regions := {region := fun _ => some 0}}

private def src := (facts 0).source crate 0
private def fn := {(linkedFunction crate 0).get (by decide +kernel) with parameters := []}

private def transfer : Route :=
  ⟨[⟨(1,[]),true⟩],(0,[]),[],[],[],[((0,[]),.fresh)],none⟩

-- A copied input cannot supply the ownership consumed by Box::leak.
#guard (routesAt (leak (.Copy ⟨1,#[]⟩)) {} 1).isNone

private def graph : Graph Step
  | 0 => some ([.write 1 []],[1])
  | 1 => some ([.route transfer],[2])
  | 2 => some ([.giveBack 0],[])
  | _ => none

private theorem matched : Matches src fn graph := by
  refine ⟨fun b => b = 0 ∨ b = 1 ∨ b = 2,.inl rfl,?_⟩
  rintro _ (rfl|rfl|rfl)
  all_goals
    refine ⟨_,_,rfl,by decide +kernel,by simp,?_,by simp,by decide +kernel,?_⟩
    · intro i u mem
      simp [Step.events,transfer,Route.events,Input.event] at mem
      repeat' (apply Or.elim mem <;> clear mem <;> intro mem)
      all_goals obtain ⟨rfl,_⟩ := mem; decide +kernel
    · first | intro _ _; rfl | simp

private theorem follows
    : Follows src fn (Flow.initial src fn) [.write 1 [],.route transfer,.giveBack 0] := by
  refine ⟨⟨rfl,trivial⟩,?_,⟨rfl,?_⟩,trivial⟩
  · refine ⟨?_,.inl (by decide),.inl (by decide),?_,by simp [transfer],?_,by simp [transfer]⟩
    · intro a h
      obtain rfl := List.mem_singleton.mp h
      exact ⟨rfl,trivial⟩
    · intro item h
      change item ∈ [((0,[]),true)] at h
      obtain rfl := List.mem_singleton.mp h
      exact rfl
    · intro dst h
      obtain rfl := List.mem_singleton.mp h
      exact ⟨by decide,rfl,by decide,.inl (by decide),by intro h; contradiction,by decide⟩
  · intro p m kind
    cases p with
    | cons => contradiction
    | nil =>
        exact ⟨⟨some .fresh,[],true⟩,.fresh,rfl,⟨rfl,by simp⟩,rfl,trivial,trivial,trivial⟩

theorem covered : LinkedCrateCoverage crate facts := by
  refine ⟨by decide +kernel,?_⟩
  intro i hi
  change i < 1 at hi
  obtain rfl : i = 0 := by omega
  refine ⟨fn,by decide +kernel,graph,linear_checks matched follows ?_ ?_⟩
  · intro j _
    match j with
    | 0 | 1 => exact ⟨⟨trivial,fun _ => List.not_mem_nil⟩,initial_allowed _,trivial⟩
    | _ + 2 => trivial
  · intro xs path
    cases path with
    | stop row sub => cases row; exact sub.trans ⟨_,rfl⟩
    | edge row step rest =>
        cases row
        obtain rfl := List.mem_singleton.mp step
        apply (List.prefix_append_right_inj _).mpr
        cases rest with
        | stop row sub => cases row; exact sub.trans ⟨_,rfl⟩
        | edge row step rest =>
            cases row
            obtain rfl := List.mem_singleton.mp step
            apply (List.prefix_append_right_inj _).mpr
            cases rest with
            | stop row sub => cases row; exact sub
            | edge row step => cases row; contradiction

end Tests.Rust.Fresh

-- A separate execution check for a hand-built caller. Its allocation
-- contract supplies uninitialized bytes and an abstract release token.
namespace Tests.Rust.OwnedResult
open Rattle Rattle.Assertions Rattle.Triples Rattle.Triples.State Rattle.Language
open Rattle.Denotation Rattle.Sep.Statements Rust.Proofs Rust.Transfers Rust.References
open Rust.Instructions Rattle.Checker Rattle.Ownership Rattle.Typing
open Rust.Borrow.Places Rust.Borrow.Flow Rust.Compatibility Rust.Embedding

private abbrev bit := Concrete.scalar .bool
private abbrev ptr := Concrete.scalar .non_null
private abbrev done := Concrete.scalar .unit

private def deref := Place.deref (.copy 2) .bool

private def normal : Body :=
  .store deref (.constant .bool 1)
  ⨾ .assign 3 (.load deref)
  ⨾ .call 4 (.function 11 []) [.copy 2]
  ⨾ .return (.copy 3)
  ⨾ .skip

private def first :=
  callReport 0 1 2 (.function 10 []) []
    (toBlock 5 1 ⨾ .skip) (.return (.constant .bool 0) ⨾ .skip)

private def plan :=
  Dispatch.start 5 (.arm [0] first (.arm [1] normal (.otherwise (.unreachable ⨾ .skip))))

variable {C : Type} {D : Declarations} {L : Logic (space C)} {claim : Claim} {P : Pred C}
  {status : Concrete} {token : Pointer → Pred C} {F : Frame D}

private def allocated (D : Declarations) (token : Pointer → Pred C) (P : Pred C)
    : Value → Pred C
  | .ptr p => StorageFor C D bit p ∗ (token p ∗ P)
  | _ => never

-- At the second arm, only a typed pointer in the payload register can
-- provide the resources needed for the first store.
private def pending (D : Declarations) (token : Pointer → Pred C) (P B : Pred C)
    (l : Locals)
    : Pred C :=
  someA
    fun p =>
      given (l 2 = some (.ptr p) ∧ HasType D ptr (.ptr p))
        (B ∗ allocated D token P (.ptr p))

-- A jump into the second block without the payload cannot justify a store.
example (l : Locals) (absent : l 2 = none) (B : Pred C)
    : Entails (pending D token P B l) never := by
  rintro _ _ ⟨p,⟨get,_⟩,_⟩
  rw [absent] at get
  contradiction

private theorem consume {m : RunClaims} {Q : Flow → Pred C}
    (machine : L.machine_state = machine_state C m)
    (out : local_type F 3 = some bit) (tmp : local_type F 4 = some done)
    (release
      : ∀ p,
          HasType D ptr (.ptr p)
          → TransferAt D L claim .value (Writable C D bit (.ptr p) ∗ (token p ∗ P))
              ⟨11,[]⟩ [.ptr p] done (fun _ => P))
    (l : Locals) (B : Pred C)
    (exit : ∀ v, HasType D bit v → Entails (B ∗ P) (Q (.returning v)))
    : body L claim (context_for F) F.locals normal l (pending D token P B l) Q := by
  by_cases valid : ∃ p, l 2 = some (.ptr p) ∧ HasType D ptr (.ptr p)
  · obtain ⟨p,get,typed⟩ := valid
    have atEntry : pending D token P B l = B ∗ allocated D token P (.ptr p) := by
      apply assertion_eq
      · rintro v r ⟨q,⟨eq,_⟩,h⟩
        cases get.symm.trans eq
        exact h
      · exact fun _ _ h => ⟨p,⟨get,typed⟩,h⟩
    rw [atEntry]
    have place : Located F l deref p bit := by
      refine ⟨?_,fun _ => rfl⟩
      intro k
      simp [get,deref,with_place,Denotation.read,as_pointer,Language.bind]
      rfl
    unfold normal
    rw [allocated,← sep_assoc,sep_comm B,sep_assoc]
    refine body_init (v := .bool true) machine place rfl Write.bool_storable rfl
      ⟨rfl,_,rfl⟩ ?_
    refine body_load (exclusive := true) machine place rfl out ?_
    intro v hv
    rw [← sep_assoc,sep_comm _ B,sep_assoc]
    refine body_call rfl rfl ?_ tmp (release p typed).frame ?_
    · simp [Language.traverse,Denotation.read,get,Denotation.update,eqb,Language.bind]
    intro _ _ _
    exact body_return (v := v) (by simp [Denotation.read,Denotation.update,eqb])
      (exit v hv)
  · rw [normal,body]
    refine ⟨fun _ => False,fun _ => never,?_,fun _ h => h.elim⟩
    rw [statement]
    apply Effects.impossible
    rintro _ _ ⟨p,ok,_⟩
    exact valid ⟨p,ok⟩

variable {interpret : C → Pred C} {claims : RunClaims} {contracts : Contracts C}
  {Z : Scene D (Stored.setting interpret D claims contracts)}
  {laws : HolderLaws Z} {s : Checker.State} {around : Around}
  {goal : Ends → Models → Prop}
  {f : Language.Function}

/-- The success edge transfers a fresh cell. The allocation failure path
    returns false. Only the successful path has a release obligation. -/
theorem safe (entry : Entry laws s around goal f) {src : Source} {g : Graph Step}
    (checked : Checks src f g) (zero : src.arm 0 = 0)
    (edge : ∀ i xs next, src.arm i = 0 → g i = some (xs,next) → ∃ j ∈ next, src.arm j = 1)
    (pc : local_type Z.typing.frame 5 = some (.scalar (.int .u32)))
    (code : f.body = plan.body) (result : Z.typing.frame.result = bit)
    (dst : local_type Z.typing.frame 0 = some status)
    (tag : local_type Z.typing.frame 1 = some (.scalar (.int .u32)))
    (address : local_type Z.typing.frame 2 = some ptr)
    (out : local_type Z.typing.frame 3 = some bit)
    (tmp : local_type Z.typing.frame 4 = some done)
    (calls
      : let S := Stored.setting interpret D claims contracts
        let c := (activation S Z.typing).claim
        let A := Z.typing.carried
        TransferAt D S.logic c (.report ptr) A ⟨10,[]⟩ [] status
          (onReport (allocated D token A) A)
        ∧ ∀ p,
            HasType D ptr (.ptr p)
            → TransferAt D S.logic c .value (Writable C D bit (.ptr p) ∗ (token p ∗ A))
                ⟨11,[]⟩ [.ptr p] done (fun _ => A))
    : Safe laws s around goal (.about .to_go_on (.before_body f.body .in_function)) := by
  classical
  apply dispatch_compatibility _ _ 2 _ checked
  apply resources_of_conditions code
  intro W hw hg ended _ l _ X
  let initial := held (hypotheses Z.typing (Checker.context_of Z s around W []) ended)
  have split : ∃ B, initial = B ∗ Z.typing.carried := by
    simp only [initial,hypotheses,besides_variables,held]
    rw [sep_comm Z.typing.carried]
    simp only [← sep_assoc]
    exact ⟨_,rfl⟩
  obtain ⟨B,eq⟩ := split
  let A := Z.typing.carried
  let own : OwnershipAt C := fun i _ y =>
    if src.arm i = 0 then B ∗ A else pending D token A B y
  let rank := fun y => if Selected 5 y 0 then 1 else 0
  let mode : Progress X.claim := .decreasing _ (measure rank).wf
  refine ⟨⟨by decide,zero⟩,pc,mode,own,?_,?_⟩
  · simp only [own,zero,↓reduceIte]
    rw [← eq]
    exact entails_refl _
  intro i point bound _ xs next row _ here selected
  have exit : ∀ v, HasType D bit v → Entails (B ∗ A) (post_of X .in_function (.returning v)) := by
    intro v typed
    rw [← eq]
    rw [← result] at typed
    exact fun u r h => ⟨typed,entry.post W hw hg ended v typed u r h⟩
  obtain low | high : src.arm i = 0 ∨ src.arm i = 1 := by omega
  · obtain ⟨j,mem,step⟩ := edge i xs next low row
    simp only [own,low,↓reduceIte]
    refine body_report rfl rfl rfl dst tag (by decide) address calls.1.frame_report ?_ ?_
    · intro a typed
      obtain ⟨p,rfl⟩ := pointer_of_non_null typed
      apply Rust.Instructions.jump _ _ pc (n := 1) (by decide)
      intro view bank h
      let y := Denotation.update (outcomeLocals here 0 1 status (some (.ptr p))) 2 (.ptr p)
      let z := Denotation.update y 5 (.int .u32 (.pos 1))
      have other : ¬ Selected 5 z 0 := by
        rintro ⟨v,get,bits⟩
        simp [z,Denotation.update,eqb] at get
        subst v
        contradiction
      have dec : rank z < rank here := by
        rw [low] at selected
        simp [rank,other,selected]
      refine ⟨dec,j,point.after xs,⟨.direct mem (by omega),?_⟩,?_⟩
      · rw [step]
        exact ⟨.int .u32 (.pos 1),by simp [Denotation.update,eqb],rfl⟩
      · simp only [step,ite_eq_right (by decide : (1:Nat) ≠ 0)]
        exact ⟨p,⟨by simp [Denotation.update,eqb],typed⟩,h⟩
    · intro _
      exact body_return (v := .bool false) rfl (exit _ ⟨rfl,_,rfl⟩)
  · simp only [own,high,ite_eq_right (by decide : (1:Nat) ≠ 0)]
    exact consume (m := claims) rfl out tmp calls.2 here B exit

end Tests.Rust.OwnedResult
