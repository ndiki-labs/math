module
import all Erdos556External.OddFinite155SharedDetours

/-! Christian Hissibini, private. The exact detour obligations are
instances of the shared table for this band. -/
namespace Erdos556External.OddFinite155_79_detours

theorem detours_79 : OddRamp76LateAdvance.verify 79 3=true ∧
    OddRamp76LateAdvance.verify 79 4=true ∧ OddRamp76LateAdvance.verify 79 5=true :=
  ⟨OddFinite155SharedDetours.all_detours 79 3 (by decide) (by decide) (by decide),
   OddFinite155SharedDetours.all_detours 79 4 (by decide) (by decide) (by decide),
   OddFinite155SharedDetours.all_detours 79 5 (by decide) (by decide) (by decide)⟩
#print axioms detours_79
end Erdos556External.OddFinite155_79_detours
