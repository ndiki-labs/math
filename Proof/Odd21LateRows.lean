module
import all Odd21Ramp
import all Erdos556External.FiniteBooleanRows

namespace Erdos556External.Odd21LateRows

open Odd21Ramp FiniteBooleanRows
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def credit (m t s : Nat) : Nat := Nat.choose t 2-(Nat.choose s 2-ceiling m s)

def orderFloor (m s : Nat) : Nat := minimumDegree m s+1

private def linkRows : Array Nat := #[16, 15, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 18, 18, 18, 19, 18, 18, 18, 18, 19, 19, 20, 18, 18, 19, 20, 21, 18, 18, 20, 21, 22, 18, 20, 21, 22, 23, 20, 21, 22, 23, 20, 21, 22, 23, 24, 21, 22, 23, 24, 21, 22, 23, 24, 25, 22, 23, 24, 25, 22, 23, 24, 25, 22, 23, 24, 25, 22, 23, 24, 25, 22, 23, 24, 25, 22, 23, 24, 25, 22]

def links (s : Nat) : Nat :=
  if 85≤s ∧ s≤169 then linkRows[s-85]?.getD 26 else 26

theorem links_range (s : Nat) : 15≤links s ∧ links s≤26 := by
  by_cases inside : 85≤s ∧ s≤169
  · have all : ∀ j : Fin 170, 85≤j.val →
        15≤linkRows[j.val-85]?.getD 26 ∧ linkRows[j.val-85]?.getD 26≤26 := by decide +kernel
    rw [links,ite_eq_left inside]
    exact all ⟨s,by omega⟩ inside.1
  simp [links,inside]

end Erdos556External.Odd21LateRows
