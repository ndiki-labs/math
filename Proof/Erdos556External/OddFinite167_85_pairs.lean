module
import all Erdos556External.OddRamp83HeadTwoNumbers
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini, private. Close the four odd lengths by
kernel-computed head, late-separator, and detour certificates. -/
namespace Erdos556External.OddFinite167_85_pairs

open FiniteBooleanRows
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem pairs_85 : OddRamp83HeadTwoNumbers.verify 85=true := by
  apply of_slices (width := 1) (by decide)
  intro i h
  change i<8 at h
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

#print axioms pairs_85
end Erdos556External.OddFinite167_85_pairs
