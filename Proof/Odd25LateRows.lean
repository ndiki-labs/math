module
import all Odd25Ramp
import all Erdos556External.FiniteBooleanRows

namespace Erdos556External.Odd25LateRows

open Odd25Ramp FiniteBooleanRows
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def credit (m t s : Nat) : Nat := Nat.choose t 2-(Nat.choose s 2-ceiling m s)

def orderFloor (m s : Nat) : Nat := minimumDegree m s+1

private def linkRows : Array Nat := #[24, 24, 24, 20, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 20, 21, 21, 21, 20, 20, 20, 21, 21, 20, 20, 20, 20, 21, 20, 20, 20, 21, 22, 23, 20, 21, 22, 23, 24, 21, 22, 23, 24, 26, 22, 23, 24, 26, 26, 23, 24, 26, 26, 23, 24, 26, 26, 23, 24, 26, 26, 23, 24, 26, 26, 23, 24, 26, 26, 23, 24, 26, 26, 23, 24, 26, 26, 23, 24, 26, 26, 23, 24, 26, 26, 23, 24, 26, 26, 23, 24]

def links (s : Nat) : Nat :=
  if 101≤s ∧ s≤201 then linkRows[s-101]?.getD 26 else 26

theorem links_range (s : Nat) : 20≤links s ∧ links s≤26 := by
  by_cases inside : 101≤s ∧ s≤201
  · have all : ∀ j : Fin 202, 101≤j.val →
        20≤linkRows[j.val-101]?.getD 26 ∧ linkRows[j.val-101]?.getD 26≤26 := by decide +kernel
    rw [links,ite_eq_left inside]
    exact all ⟨s,by omega⟩ inside.1
  simp [links,inside]

end Erdos556External.Odd25LateRows
