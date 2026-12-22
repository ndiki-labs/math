module
import all Erdos556External.Odd153RampHeadTwoNumbers
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini, private. Reflected arithmetic used by the
actual C153 colouring theorem. -/
namespace Erdos556External.OddFinite153_76_pairs

open FiniteBooleanRows 
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem pairs_76 : Odd153RampHeadTwoNumbers.verify 76=true := by
  apply of_slices (width := 1) (by decide)
  intro i h
  change i<3 at h
  have cases : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases cases with rfl | rfl | rfl <;> decide +kernel

#print axioms pairs_76
end Erdos556External.OddFinite153_76_pairs
