module
import all C8MixedRim23At6Part01
import all C8MixedRim23At6Part02
import all C8MixedRim23At6Part03
import all C8MixedRim23At6Part04
import all C8MixedRim23At6Part05
import all C8MixedRim23At6Part06
import all C8MixedRim23At6Part07
import all C8MixedRim23At6Part08
import all C8MixedRim23At6Part09
import all C8MixedRim23At6Part10
import all C8MixedRim23At6Part11
import all C8MixedRim23At6Part12
import all C8MixedRimCover
import all C8SharedRim23

/-! Christian Hissibini, private. Checked attachment certificate schedule. -/
namespace Erdos556External.C8MixedRimCover
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def cells : List (Cell sharedRows23 79) := part23At6n1++part23At6n2++part23At6n3++part23At6n4++part23At6n5++part23At6n6++part23At6n7++part23At6n8++part23At6n9++part23At6n10++part23At6n11++part23At6n12
private theorem allProfiles : C8FastRimProfiles.normalized 23 6=cells.map profile := by decide +kernel

theorem bound23At6 {n : Nat} (G : Graph n) (f : Fin 23 → Fin n) (once : Function.Injective f)
    (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast 24) (avoid : ¬ContainsExact G 8) (x : Fin n)
    (away : ∀ i,x≠f i) (hits : 6≤G.neighbourCountOn f x) : (G.induced f).edgeCount≤79 :=
  actual G f (by decide) once rim longest avoid x away (by decide) hits
    sharedRows23 sharedCheck23 cells (allProfiles ▸ List.Subset.refl _)

#print axioms bound23At6
end Erdos556External.C8MixedRimCover
