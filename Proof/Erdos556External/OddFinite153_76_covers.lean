module
import all Erdos556External.Odd153RampCutNumbers
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini, private. Reflected arithmetic used by the
actual C153 colouring theorem. -/
namespace Erdos556External.OddFinite153_76_covers

open FiniteBooleanRows Odd153RampCutNumbers
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem covers_76 : Odd153RampCutNumbers.verify 76=true := by
  apply of_slices (width := 16) (by decide)
  intro i h
  change i<19 at h
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

#print axioms covers_76
end Erdos556External.OddFinite153_76_covers
