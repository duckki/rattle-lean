-- Local: Check alias-returning call instructions against explicit result contracts.
module

public import Rust.Proofs.Coverage.Dispatch

@[expose] public section
namespace Rust.Coverage
open Rattle.Language Rattle.Sep.Statements
open Rust.Borrow Rust.Borrow.Places Rust.Borrow.Flow Rust.References Rust.Transfers

abbrev AliasTable := Nat → Option Nat

def withAliases (base : RegisterTypes) (alias : AliasTable) : RegisterTypes :=
  {
    base with
      returns :=
        fun c =>
          match alias c.id with
          | some n => .alias n
          | none => base.returns c
  }

-- These instructions do not inspect the backing storage. Any incoming
-- location map is valid, including at joins with different origins.
def unrestricted (_ : Nat) (_ : Locations) := True

variable {D : Declarations} {F : Frame D} {s : Source} {f : Function}
  {args : RegisterTypes} {pc count : Nat} {next : List Nat} {alias : AliasTable}

def routed (frame : Frame D) (src : Source) (fn : Function) (base : RegisterTypes)
    (calls : DirectCalls base) (aliases : AliasTable) (n reg : Nat) (edges : List Nat)
    : List Action → Body → Bool
  | [], .seq (.assign k (.operand (.constant (.int .u32) bits))) .skip =>
      decide
        (k = reg
          ∧ bits < 2 ^ 32
          ∧ local_type frame k = some (.scalar (.int .u32))
          ∧ src.reference k = none
          ∧ ∃ j ∈ edges, src.arm j = bits ∧ src.arm j < n)
  | [.inl (i,⟨[],a⟩)],.seq (.return (.copy j)) .skip =>
      decide
        (i = j
          ∧ (a = .copy ∨ a = .move)
          ∧ j < (local_types fn).length
          ∧ local_type frame j = some frame.result)
  | .inr r :: xs, .seq (.call dst (.function id []) ops) tail =>
      (calls.signature id).any
        fun (ps,c) =>
          (aliases id).any
            fun pos =>
              (parse frame fn ps ops (r.arguments.map Flow.Input.event)).any
                fun parsed =>
                  parsed.rest.isEmpty
                  && decide
                      (local_type frame dst = some c
                        ∧ ∃ i ∈ List.range (local_types fn).length,
                            ops[pos]? = some (.copy i)
                            ∧ (src.reference i).isSome = true
                            ∧ src.reference dst = src.reference i
                            ∧ r
                              = ⟨
                                r.arguments,(dst,[]),[((i,[]),(dst,[]))],
                                r.requires,[],[],
                                none
                              ⟩)
                  && routed frame src fn base calls aliases n reg edges xs tail
  | _,_ => false

theorem routed_sound {calls : DirectCalls args} {xs b}
    (ok : routed F s f args calls alias count pc next xs b) (starts : Locations)
    : Operations F f s (withAliases args alias) (edgeTo s count pc unrestricted next)
        starts xs b := by
  unfold routed at ok
  split at ok
  · obtain ⟨rfl,lt,slot,plain,j,mem,eq,small⟩ := of_decide_eq_true ok
    exact .jump slot plain lt ⟨rfl,j,mem,eq,small,trivial⟩
  · obtain ⟨rfl,(rfl|rfl),lt,ty⟩ := of_decide_eq_true ok
    · exact .ret (move := false) lt ty
    · exact .ret (move := true) lt ty
  · rename_i r rest dst id ops tail
    cases h : calls.signature id with
    | none => simp [h] at ok
    | some pair =>
        obtain ⟨ps,c⟩ := pair
        cases g : alias id with
        | none => simp [h,g] at ok
        | some pos =>
            simp only [h,g,Option.any] at ok
            obtain ⟨parsed,valid⟩ := any_witness ok
            simp only [Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq] at valid
            obtain ⟨⟨empty,ty,i,_,op,has,same,eq⟩,more⟩ := valid
            obtain ⟨m,kind⟩ := Option.isSome_iff_exists.mp has
            have reads := parsed.typed
            have shape := parsed.shape
            rw [empty,List.append_nil] at shape
            rw [← shape] at reads
            rw [eq]
            refine .routedCall rfl (fun _ => rfl) (fun _ => rfl)
              (calls.declared id ps c h) reads ty ?_
              (routed_sound more (focus starts dst (starts i)))
            simp only [withAliases,g]
            exact .alias op kind (same.trans kind)
  · contradiction
termination_by xs.length

def routedCheck (frame : Frame D) (src : Source) (fn : Function) (base : RegisterTypes)
    (calls : DirectCalls base) (aliases : AliasTable) (n : Nat) :=
  verifyDispatch frame src fn (withAliases base aliases) n
    fun j reg raw edges b =>
      (src.routes j).any
        fun table =>
          routed frame src fn base calls aliases n reg edges (actions 0 raw table) b

theorem routedCheck_sound {calls : DirectCalls args}
    (ok : routedCheck F s f args calls alias count)
    : WellTyped F s f (.registers (withAliases args alias)) := by
  refine verifyDispatch_sound (invariant := unrestricted) trivial ?_ ok
  intro j reg raw edges b starts _ pass
  cases h : s.routes j with
  | none => simp [h] at pass
  | some table =>
      simp only [h,Option.any] at pass
      exact ⟨table,rfl,.ordinary (routed_sound pass starts)⟩

end Rust.Coverage
