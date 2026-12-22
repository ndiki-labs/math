module
import all OddFlexibleCheckedTwoCuts

namespace Erdos556External.Odd42LayerProfiles

open Erdos556 RamseyC9 OddGeneralLayerSchedule OddFlexibleTwoCuts
set_option autoImplicit false
set_option maxRecDepth 16384

def first : Profile :=
  ⟨42,18872,244,[195,220,236,244],
    by decide +kernel,by decide,by decide,by decide +kernel⟩

def second : Profile :=
  ⟨42,18553,244,[193,217,233,241,244],
    by decide +kernel,by decide,by decide,by decide +kernel⟩

theorem ramsey85_from_departure (depart : Departure 42) :
    RamseyProperty 85 337 :=
  OddFlexibleCheckedTwoCuts.ramsey (by decide) (by decide) first second
    rfl (by decide) rfl (by decide) depart

#print axioms ramsey85_from_departure
end Erdos556External.Odd42LayerProfiles
