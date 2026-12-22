module
import all Erdos556External.OddFinite155SharedDetours

/-! Christian Hissibini, private. The exact detour obligations are
instances of the shared table for this band. -/
namespace Erdos556External.OddFinite155_78_detours

theorem detours_78 : OddRamp76LateAdvance.verify 78 3=true ∧
    OddRamp76LateAdvance.verify 78 4=true ∧ OddRamp76LateAdvance.verify 78 5=true :=
  ⟨OddFinite155SharedDetours.all_detours 78 3 (by decide) (by decide) (by decide),
   OddFinite155SharedDetours.all_detours 78 4 (by decide) (by decide) (by decide),
   OddFinite155SharedDetours.all_detours 78 5 (by decide) (by decide) (by decide)⟩
#print axioms detours_78
end Erdos556External.OddFinite155_78_detours
