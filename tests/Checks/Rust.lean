-- Local: Regression proofs for the Rust adaptation of Rattle.
module

public import Rust

@[expose] public section

namespace Tests.Rust
open Rattle.Trees Rattle.Language Rattle.Denotation

private theorem root_ret {E : Signature} {A : Type} {x : Tree E A} {a : A}
    (h : x.raw.out.1 = .ret a)
    : root x = .ret a := by
  unfold root
  generalize x.raw.out = p at *
  rcases p with ⟨s, f⟩
  change s = _ at h
  cases h
  rfl

private theorem bind_ret {E : Signature} {A B : Type} {x : Tree E A}
    {f : A → Tree E B} {a : A} {b : B}
    (h : x.raw.out.1 = .ret a) (k : (f a).raw.out.1 = .ret b)
    : (x >>= f).raw.out.1 = .ret b := by
  change (Encoding.split (grow_bind f (.inl x))).1 = _
  simp only [grow_bind]
  rw [root_ret h]
  change (Encoding.split (map_children Sum.inr (root (f a)))).1 = _
  rw [root_ret k]
  rfl

-- Expected MIR for the control-flow fixtures.
namespace Expected

def jump (pc : Local) (target : Nat) : Statement :=
  .assign pc (.operand (.constant (.int .u32) target))

def cfg (pc : Local) (blocks : List Body) : Body :=
  let arms :=
    blocks.zipIdx.foldr (fun (body, i) rest => Arms.arm [i] body rest)
      (.otherwise (.unreachable ⨾ .skip))
  jump pc 0 ⨾ .loop (.switch (.copy pc) arms ⨾ .skip) ⨾ .skip

end Expected

-- The pinned typed-body convention always reserves these eight locals.
def scratchTypes : List Ty :=
  [.non_null,.non_null,.usize,.int .u32,.unit,.raw_pointer,.non_null,.non_null]

def boolRefTerms : List Term := [.type_term .bool,.type_term .non_null]

def identity : Rattle.Language.Function :=
  ⟨
    ⟨1, []⟩,
    [.generic 0],
    .generic 0,
    .generic 0 :: scratchTypes,
    .assign 1 (.operand (.copy 0)) ⨾ .return (.copy 1) ⨾ .skip
  ⟩

-- In any instantiated context, every well-typed input comes straight back.
-- The comparison driver also applies this proof to the freshly imported body.
theorem identity_with_scratch (scratch : List Ty) (c : Context) (v : Value)
    (h : has_type c v (.generic 0) = true)
    : root (run_function c {identity with variables := .generic 0 :: scratch} [v])
      = .ret v := by
  apply root_ret
  simp only [run_function, identity, have_types, h, Bool.true_and, only_if,
    Bool.cond_true]
  refine bind_ret (a := fun i => [v][i]?) rfl ?_
  refine bind_ret (a := .returning v) ?_ ?_
  · refine bind_ret (a := .normally (update (fun i => [v][i]?) 1 v)) ?_ ?_
    · refine bind_ret (a := v) rfl ?_
      simp only [finish_with, write, local_types, List.cons_append, List.nil_append,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Rattle.Language.bind, only_if,
        h, Bool.cond_true]
      rfl
    · rfl
  · simp only [returned_value, h, only_if, Bool.cond_true]
    rfl

theorem generic_identity (c : Context) (v : Value) (h : has_type c v (.generic 0) = true)
    : root (run_function c identity [v]) = .ret v :=
  identity_with_scratch scratchTypes c v h

end Tests.Rust
