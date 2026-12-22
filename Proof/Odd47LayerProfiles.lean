module
import all OddFlexibleCheckedTwoCuts

namespace Erdos556External.Odd47LayerProfiles

open Erdos556 RamseyC9 OddGeneralLayerSchedule OddFlexibleTwoCuts
set_option autoImplicit false
set_option maxRecDepth 16384

def first : Profile :=
  ⟨47,23626,273,[218,246,264,273],
    by decide +kernel,by decide,by decide,by decide +kernel⟩

def second : Profile :=
  ⟨47,23230,273,[216,242,260,269,273],
    by decide +kernel,by decide,by decide,by decide +kernel⟩

theorem ramsey95_from_departure (depart : Departure 47) :
    RamseyProperty 95 377 :=
  OddFlexibleCheckedTwoCuts.ramsey (by decide) (by decide) first second
    rfl (by decide) rfl (by decide) depart

#print axioms ramsey95_from_departure
end Erdos556External.Odd47LayerProfiles
