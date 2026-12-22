module
import all C8MixedRim25At8Part01
import all C8MixedRim25At8Part02
import all C8MixedRim25At8Part03
import all C8MixedRim25At8Part04
import all C8MixedRim25At8Part05
import all C8MixedRim25At8Part06
import all C8MixedRim25At8Part07
import all C8MixedRimCover
import all C8SharedRim25

/-! Christian Hissibini, private. Checked attachment certificate schedule. -/
namespace Erdos556External.C8MixedRimCover
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def cells : List (Cell sharedRows25 95) := part25At8n1++part25At8n2++part25At8n3++part25At8n4++part25At8n5++part25At8n6++part25At8n7
private theorem allProfiles : C8FastRimProfiles.normalized 25 8=cells.map profile := by decide +kernel

theorem bound25At8 {n : Nat} (G : Graph n) (f : Fin 25 → Fin n) (once : Function.Injective f)
    (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast 26) (avoid : ¬ContainsExact G 8) (x : Fin n)
    (away : ∀ i,x≠f i) (hits : 8≤G.neighbourCountOn f x) : (G.induced f).edgeCount≤95 :=
  actual G f (by decide) once rim longest avoid x away (by decide) hits
    sharedRows25 sharedCheck25 cells (allProfiles ▸ List.Subset.refl _)

#print axioms bound25At8
end Erdos556External.C8MixedRimCover
