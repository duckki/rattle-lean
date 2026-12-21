-- Local: Lean implementations of the AnTT native primitives.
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
