module
import all Erdos556External.OddFinite167SharedDetours

/-! Christian Hissibini, private. The exact detour obligations are
instances of the shared table for this band. -/
namespace Erdos556External.OddFinite167_83_detours

theorem detours_83 : OddRamp83LateAdvance.verify 83 3=true ∧
    OddRamp83LateAdvance.verify 83 4=true ∧ OddRamp83LateAdvance.verify 83 5=true :=
  ⟨OddFinite167SharedDetours.all_detours 83 3 (by decide) (by decide) (by decide),
   OddFinite167SharedDetours.all_detours 83 4 (by decide) (by decide) (by decide),
   OddFinite167SharedDetours.all_detours 83 5 (by decide) (by decide) (by decide)⟩
#print axioms detours_83
end Erdos556External.OddFinite167_83_detours
