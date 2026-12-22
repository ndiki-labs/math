module
import all Odd22Ramp
import all Erdos556External.FiniteBooleanRows

namespace Erdos556External.Odd22LateRows

open Odd22Ramp FiniteBooleanRows
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def credit (m t s : Nat) : Nat := Nat.choose t 2-(Nat.choose s 2-ceiling m s)

def orderFloor (m s : Nat) : Nat := minimumDegree m s+1

private def linkRows : Array Nat := #[16, 15, 16, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 20, 18, 18, 18, 19, 19, 18, 18, 18, 19, 20, 20, 18, 18, 19, 19, 18, 18, 18, 19, 20, 18, 18, 18, 20, 18, 18, 18, 20, 22, 18, 18, 20, 22, 23, 24, 20, 22, 23, 24, 20, 22, 23, 24, 25, 25, 23, 24, 25, 25, 23, 24, 25, 25, 23, 24, 25, 25, 23, 24, 25, 25, 23, 24, 25, 25, 23, 24, 25, 25, 23, 24, 25, 25, 23]

def links (s : Nat) : Nat :=
  if 89≤s ∧ s≤177 then linkRows[s-89]?.getD 26 else 26

theorem links_range (s : Nat) : 15≤links s ∧ links s≤26 := by
  by_cases inside : 89≤s ∧ s≤177
  · have all : ∀ j : Fin 178, 89≤j.val →
        15≤linkRows[j.val-89]?.getD 26 ∧ linkRows[j.val-89]?.getD 26≤26 := by decide +kernel
    rw [links,ite_eq_left inside]
    exact all ⟨s,by omega⟩ inside.1
  simp [links,inside]

end Erdos556External.Odd22LateRows
