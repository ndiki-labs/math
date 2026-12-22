module
import all Erdos556External.OddFinite155SharedDetours

/-! Christian Hissibini, private. The exact detour obligations are
instances of the shared table for this band. -/
namespace Erdos556External.OddFinite155_81_detours

theorem detours_81 : OddRamp76LateAdvance.verify 81 3=true ∧
    OddRamp76LateAdvance.verify 81 4=true ∧ OddRamp76LateAdvance.verify 81 5=true :=
  ⟨OddFinite155SharedDetours.all_detours 81 3 (by decide) (by decide) (by decide),
   OddFinite155SharedDetours.all_detours 81 4 (by decide) (by decide) (by decide),
   OddFinite155SharedDetours.all_detours 81 5 (by decide) (by decide) (by decide)⟩
#print axioms detours_81
end Erdos556External.OddFinite155_81_detours
