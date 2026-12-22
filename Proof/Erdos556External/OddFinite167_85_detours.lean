module
import all Erdos556External.OddFinite167SharedDetours

/-! Christian Hissibini, private. The exact detour obligations are
instances of the shared table for this band. -/
namespace Erdos556External.OddFinite167_85_detours

theorem detours_85 : OddRamp83LateAdvance.verify 85 3=true ∧
    OddRamp83LateAdvance.verify 85 4=true ∧ OddRamp83LateAdvance.verify 85 5=true :=
  ⟨OddFinite167SharedDetours.all_detours 85 3 (by decide) (by decide) (by decide),
   OddFinite167SharedDetours.all_detours 85 4 (by decide) (by decide) (by decide),
   OddFinite167SharedDetours.all_detours 85 5 (by decide) (by decide) (by decide)⟩
#print axioms detours_85
end Erdos556External.OddFinite167_85_detours
