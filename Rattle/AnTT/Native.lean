-- Lean counterparts of the native AnTT primitives used by the semantics.
module

@[expose] public section
namespace Rattle

abbrev eqb := Nat.beq
abbrev leb := Nat.ble
abbrev ltb := Nat.blt
abbrev beq := Bool.beq

def all_below : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p n && all_below n p

end Rattle
