module
import all C8TwoFan14Part01
import all C8TwoFan14Part02
import all C8TwoFan14Part03
import all C8TwoFan14Part04
import all C8TwoFanProfiles

/-! Christian Hissibini, private. Cycle witnesses for pairs of exterior attachments. -/
namespace Erdos556External.C8TwoFanProfiles
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def certificates : List (First 14 4) := certified14Part1++certified14Part2++certified14Part3++certified14Part4
private theorem cover : C8FastRimProfiles.normalized 14 4 = certificates.map First.profile := by decide +kernel

theorem no_two14 {n : Nat} (G : Graph n) (f : Fin 14 → Fin n)
    (once : Function.Injective f) (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast 15) (avoid : ¬ContainsExact G 8)
    (u v : Fin n) (different : u≠v) (uOff : ∀ i,u≠f i) (vOff : ∀ i,v≠f i)
    (manyU : 4≤G.neighbourCountOn f u) (manyV : 4≤G.neighbourCountOn f v) : False :=
  excludes G f (by decide) once rim longest avoid u v different uOff vOff (by decide) manyU manyV
    certificates (cover ▸ List.Subset.refl _)

#print axioms no_two14
end Erdos556External.C8TwoFanProfiles
