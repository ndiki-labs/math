module
import all OddFlexibleTwoCuts

namespace Erdos556External.OddFlexibleCheckedTwoCuts
open Erdos556 RamseyC9 OddCutBudgetArithmetic188 OddTwoCuts188
open OddGeneralLayerSchedule OddFlexibleTwoCuts
set_option autoImplicit false

/-- The same checked graph argument consumes two numerical profiles for each
value of m in the supported range. -/
theorem ramsey {m : Nat} (lo : 37≤m) (hi : m≤64)
    (first second : Profile)
    (firstOrder : first.m=m) (firstFloor : first.edgeFloor=(total m+2)/3)
    (secondOrder : second.m=m) (secondDensity : second.edgeFloor=secondFloor m)
    (depart : Departure m) : RamseyProperty (2*m+1) (8*m+1) := by
  apply ramsey_from_profiles lo hi _ _ depart
  · obtain ⟨order,floor,target,steps,schedule,room,enough,shore⟩ := first
    change order=m at firstOrder
    subst order
    change floor=(total m+2)/3 at firstFloor
    subst floor
    exact OddGeneralActualLayerStop.from_initial
      ⟨m,(total m+2)/3,target,steps,schedule,room,enough,shore⟩
  · obtain ⟨order,floor,target,steps,schedule,room,enough,shore⟩ := second
    change order=m at secondOrder
    subst order
    change floor=secondFloor m at secondDensity
    subst floor
    exact OddGeneralActualLayerStop.from_initial
      ⟨m,secondFloor m,target,steps,schedule,room,enough,shore⟩

#print axioms ramsey
end Erdos556External.OddFlexibleCheckedTwoCuts
