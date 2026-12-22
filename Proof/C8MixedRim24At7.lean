module
import all C8MixedRim24At7Part01
import all C8MixedRim24At7Part02
import all C8MixedRim24At7Part03
import all C8MixedRim24At7Part04
import all C8MixedRim24At7Part05
import all C8MixedRim24At7Part06
import all C8MixedRim24At7Part07
import all C8MixedRim24At7Part08
import all C8MixedRim24At7Part09
import all C8MixedRim24At7Part10
import all C8MixedRim24At7Part11
import all C8MixedRim24At7Part12
import all C8MixedRim24At7Part13
import all C8MixedRim24At7Part14
import all C8MixedRimCover
import all C8SharedRim24

/-! Christian Hissibini, private. Checked attachment certificate schedule. -/
namespace Erdos556External.C8MixedRimCover
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def cells : List (Cell sharedRows24 85) := part24At7n1++part24At7n2++part24At7n3++part24At7n4++part24At7n5++part24At7n6++part24At7n7++part24At7n8++part24At7n9++part24At7n10++part24At7n11++part24At7n12++part24At7n13++part24At7n14
private theorem allProfiles : C8FastRimProfiles.normalized 24 7=cells.map profile := by decide +kernel

theorem bound24At7 {n : Nat} (G : Graph n) (f : Fin 24 → Fin n) (once : Function.Injective f)
    (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast 25) (avoid : ¬ContainsExact G 8) (x : Fin n)
    (away : ∀ i,x≠f i) (hits : 7≤G.neighbourCountOn f x) : (G.induced f).edgeCount≤85 :=
  actual G f (by decide) once rim longest avoid x away (by decide) hits
    sharedRows24 sharedCheck24 cells (allProfiles ▸ List.Subset.refl _)

#print axioms bound24At7
end Erdos556External.C8MixedRimCover
