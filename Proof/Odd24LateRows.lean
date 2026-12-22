module
import all Odd24Ramp
import all Erdos556External.FiniteBooleanRows

namespace Erdos556External.Odd24LateRows

open Odd24Ramp FiniteBooleanRows
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def credit (m t s : Nat) : Nat := Nat.choose t 2-(Nat.choose s 2-ceiling m s)

def orderFloor (m s : Nat) : Nat := minimumDegree m s+1

private def linkRows : Array Nat := #[20, 20, 20, 19, 19, 19, 19, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 21, 21, 21, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 21, 21, 21, 19, 19, 20, 21, 22, 19, 19, 21, 22, 24, 19, 20, 22, 24, 19, 20, 22, 24, 26, 26, 22, 24, 26, 26, 22, 24, 26, 26, 22, 24, 26, 26, 22, 24, 26, 26, 22, 24, 26, 26, 22, 24, 26, 26, 22, 24, 26, 26, 22, 24, 26, 26, 22, 24, 26, 26, 22, 24]

def links (s : Nat) : Nat :=
  if 97≤s ∧ s≤193 then linkRows[s-97]?.getD 26 else 26

theorem links_range (s : Nat) : 19≤links s ∧ links s≤26 := by
  by_cases inside : 97≤s ∧ s≤193
  · have all : ∀ j : Fin 194, 97≤j.val →
        19≤linkRows[j.val-97]?.getD 26 ∧ linkRows[j.val-97]?.getD 26≤26 := by decide +kernel
    rw [links,ite_eq_left inside]
    exact all ⟨s,by omega⟩ inside.1
  simp [links,inside]

end Erdos556External.Odd24LateRows
