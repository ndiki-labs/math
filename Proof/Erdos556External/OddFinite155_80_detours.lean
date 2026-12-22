module
import all Erdos556External.OddFinite155SharedDetours

/-! Christian Hissibini, private. The exact detour obligations are
instances of the shared table for this band. -/
namespace Erdos556External.OddFinite155_80_detours

theorem detours_80 : OddRamp76LateAdvance.verify 80 3=true ∧
    OddRamp76LateAdvance.verify 80 4=true ∧ OddRamp76LateAdvance.verify 80 5=true :=
  ⟨OddFinite155SharedDetours.all_detours 80 3 (by decide) (by decide) (by decide),
   OddFinite155SharedDetours.all_detours 80 4 (by decide) (by decide) (by decide),
   OddFinite155SharedDetours.all_detours 80 5 (by decide) (by decide) (by decide)⟩
#print axioms detours_80
end Erdos556External.OddFinite155_80_detours
