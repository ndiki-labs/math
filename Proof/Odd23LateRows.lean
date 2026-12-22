module
import all Odd23Ramp
import all Erdos556External.FiniteBooleanRows

namespace Erdos556External.Odd23LateRows

open Odd23Ramp FiniteBooleanRows
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def credit (m t s : Nat) : Nat := Nat.choose t 2-(Nat.choose s 2-ceiling m s)

def orderFloor (m s : Nat) : Nat := minimumDegree m s+1

private def linkRows : Array Nat := #[16, 15, 16, 18, 19, 19, 19, 19, 19, 21, 21, 21, 21, 21, 22, 22, 22, 21, 21, 19, 19, 19, 20, 18, 18, 19, 19, 19, 20, 18, 18, 19, 19, 21, 18, 19, 19, 19, 20, 18, 18, 19, 20, 22, 18, 19, 20, 22, 24, 19, 20, 22, 24, 25, 20, 22, 24, 25, 25, 22, 24, 25, 25, 22, 24, 25, 25, 22, 24, 25, 25, 22, 24, 25, 25, 22, 24, 25, 25, 22, 24, 25, 25, 22, 24, 25, 25, 22, 24, 25, 25, 22, 24]

def links (s : Nat) : Nat :=
  if 93≤s ∧ s≤185 then linkRows[s-93]?.getD 26 else 26

theorem links_range (s : Nat) : 15≤links s ∧ links s≤26 := by
  by_cases inside : 93≤s ∧ s≤185
  · have all : ∀ j : Fin 186, 93≤j.val →
        15≤linkRows[j.val-93]?.getD 26 ∧ linkRows[j.val-93]?.getD 26≤26 := by decide +kernel
    rw [links,ite_eq_left inside]
    exact all ⟨s,by omega⟩ inside.1
  simp [links,inside]

end Erdos556External.Odd23LateRows
