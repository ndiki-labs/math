module
import all Erdos556External.OddFinite167SharedDetours

/-! Christian Hissibini, private. The exact detour obligations are
instances of the shared table for this band. -/
namespace Erdos556External.OddFinite167_86_detours

theorem detours_86 : OddRamp83LateAdvance.verify 86 3=true ∧
    OddRamp83LateAdvance.verify 86 4=true ∧ OddRamp83LateAdvance.verify 86 5=true :=
  ⟨OddFinite167SharedDetours.all_detours 86 3 (by decide) (by decide) (by decide),
   OddFinite167SharedDetours.all_detours 86 4 (by decide) (by decide) (by decide),
   OddFinite167SharedDetours.all_detours 86 5 (by decide) (by decide) (by decide)⟩
#print axioms detours_86
end Erdos556External.OddFinite167_86_detours
