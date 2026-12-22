module
import all Erdos556External.OddRamp83CutNumbers
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini, private. Close the four odd lengths by
kernel-computed head, late-separator, and detour certificates. -/
namespace Erdos556External.OddFinite167_86_covers

open FiniteBooleanRows
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers_86 : OddRamp83CutNumbers.verify 86=true := by
  apply of_slices (width := 16) (by decide)
  intro i h
  change i<22 at h
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

#print axioms covers_86
end Erdos556External.OddFinite167_86_covers
