module
import all C8MixedRim20At6Part01
import all C8MixedRim20At6Part02
import all C8MixedRim20At6Part03
import all C8MixedRimCover
import all C8SharedRim20

/-! Christian Hissibini, private. Checked attachment certificate schedule. -/
namespace Erdos556External.C8MixedRimCover
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def cells : List (Cell sharedRows20 53) := part20At6n1++part20At6n2++part20At6n3
private theorem allProfiles : C8FastRimProfiles.normalized 20 6=cells.map profile := by decide +kernel

theorem bound20At6 {n : Nat} (G : Graph n) (f : Fin 20 → Fin n) (once : Function.Injective f)
    (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast 21) (avoid : ¬ContainsExact G 8) (x : Fin n)
    (away : ∀ i,x≠f i) (hits : 6≤G.neighbourCountOn f x) : (G.induced f).edgeCount≤53 :=
  actual G f (by decide) once rim longest avoid x away (by decide) hits
    sharedRows20 sharedCheck20 cells (allProfiles ▸ List.Subset.refl _)

#print axioms bound20At6
end Erdos556External.C8MixedRimCover
