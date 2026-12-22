module
import all C8MixedRim21At7Part01
import all C8MixedRim21At7Part02
import all C8MixedRim21At7Part03
import all C8MixedRimCover
import all C8SharedRim21

/-! Christian Hissibini, private. Checked attachment certificate schedule. -/
namespace Erdos556External.C8MixedRimCover
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def cells : List (Cell sharedRows21 47) := part21At7n1++part21At7n2++part21At7n3
private theorem allProfiles : C8FastRimProfiles.normalized 21 7=cells.map profile := by decide +kernel

theorem bound21At7 {n : Nat} (G : Graph n) (f : Fin 21 → Fin n) (once : Function.Injective f)
    (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast 22) (avoid : ¬ContainsExact G 8) (x : Fin n)
    (away : ∀ i,x≠f i) (hits : 7≤G.neighbourCountOn f x) : (G.induced f).edgeCount≤47 :=
  actual G f (by decide) once rim longest avoid x away (by decide) hits
    sharedRows21 sharedCheck21 cells (allProfiles ▸ List.Subset.refl _)

#print axioms bound21At7
end Erdos556External.C8MixedRimCover
