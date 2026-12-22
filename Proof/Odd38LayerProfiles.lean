module
import all OddFlexibleCheckedTwoCuts

namespace Erdos556External.Odd38LayerProfiles

open Erdos556 RamseyC9 OddGeneralLayerSchedule OddFlexibleTwoCuts
set_option autoImplicit false
set_option maxRecDepth 16384

def first : Profile :=
  ⟨38,15454,219,[176,199,214,219],
    by decide +kernel,by decide,by decide,by decide +kernel⟩

def second : Profile :=
  ⟨38,15189,219,[175,196,211,218,219],
    by decide +kernel,by decide,by decide,by decide +kernel⟩

theorem ramsey77_from_departure (depart : Departure 38) : RamseyProperty 77 305 :=
  OddFlexibleCheckedTwoCuts.ramsey (by decide) (by decide) first second
    rfl (by decide) rfl (by decide) depart

#print axioms ramsey77_from_departure
end Erdos556External.Odd38LayerProfiles
