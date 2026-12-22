module
import all Erdos556External.OddFinite155SharedDetours

/-! Christian Hissibini, private. The exact detour obligations are
instances of the shared table for this band. -/
namespace Erdos556External.OddFinite155_82_detours

theorem detours_82 : OddRamp76LateAdvance.verify 82 3=true ∧
    OddRamp76LateAdvance.verify 82 4=true ∧ OddRamp76LateAdvance.verify 82 5=true :=
  ⟨OddFinite155SharedDetours.all_detours 82 3 (by decide) (by decide) (by decide),
   OddFinite155SharedDetours.all_detours 82 4 (by decide) (by decide) (by decide),
   OddFinite155SharedDetours.all_detours 82 5 (by decide) (by decide) (by decide)⟩
#print axioms detours_82
end Erdos556External.OddFinite155_82_detours
