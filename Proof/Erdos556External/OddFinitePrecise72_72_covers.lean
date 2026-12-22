module
import all Erdos556External.OddPreciseRamp72CutNumbers
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini, private. A necessary premise of the actual
colouring proof for the shorter odd ramp. -/
namespace Erdos556External.OddFinitePrecise72_72_covers

open FiniteBooleanRows 
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers : OddPreciseRamp72CutNumbers.verify 72=true := by
  apply of_slices (width := 16) (by decide)
  intro i h
  change i<18 at h
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

#print axioms covers

end Erdos556External.OddFinitePrecise72_72_covers
