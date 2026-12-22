module
import all Odd67HeadTriple
import all Odd67HeadTwoNumbers
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini, private. Exact head separator certificates. -/
namespace Erdos556External.Odd67Cert69Pairs

open FiniteBooleanRows
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem pairs : Odd67HeadTwoNumbers.verify 69=true := by
  apply of_slices (width:=1) (by decide)
  intro j hj
  change j<6 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms pairs
end Erdos556External.Odd67Cert69Pairs
