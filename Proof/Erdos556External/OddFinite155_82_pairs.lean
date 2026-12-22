module
import all Erdos556External.OddRamp76HeadTwoNumbers
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini, private. The six configurations use the
reflected head separators, late separators, and three sizes of detours. -/
namespace Erdos556External.OddFinite155_82_pairs

open FiniteBooleanRows
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem pairs_82 : OddRamp76HeadTwoNumbers.verify 82=true := by
  apply of_slices (width := 1) (by decide)
  intro i h
  change i<8 at h
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

#print axioms pairs_82
end Erdos556External.OddFinite155_82_pairs
