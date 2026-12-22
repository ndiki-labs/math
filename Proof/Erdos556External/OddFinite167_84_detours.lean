module
import all Erdos556External.OddFinite167SharedDetours

/-! Christian Hissibini, private. The exact detour obligations are
instances of the shared table for this band. -/
namespace Erdos556External.OddFinite167_84_detours

theorem detours_84 : OddRamp83LateAdvance.verify 84 3=true ∧
    OddRamp83LateAdvance.verify 84 4=true ∧ OddRamp83LateAdvance.verify 84 5=true :=
  ⟨OddFinite167SharedDetours.all_detours 84 3 (by decide) (by decide) (by decide),
   OddFinite167SharedDetours.all_detours 84 4 (by decide) (by decide) (by decide),
   OddFinite167SharedDetours.all_detours 84 5 (by decide) (by decide) (by decide)⟩
#print axioms detours_84
end Erdos556External.OddFinite167_84_detours
