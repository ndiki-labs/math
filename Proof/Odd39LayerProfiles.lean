module
import all OddFlexibleCheckedTwoCuts

namespace Erdos556External.Odd39LayerProfiles

open Erdos556 RamseyC9 OddGeneralLayerSchedule OddFlexibleTwoCuts
set_option autoImplicit false
set_option maxRecDepth 16384

def first : Profile :=
  ⟨39,16276,225,[181,204,219,225],
    by decide +kernel,by decide,by decide,by decide +kernel⟩

def second : Profile :=
  ⟨39,15998,225,[179,201,216,223,225],
    by decide +kernel,by decide,by decide,by decide +kernel⟩

theorem ramsey79_from_departure (depart : Departure 39) : RamseyProperty 79 313 :=
  OddFlexibleCheckedTwoCuts.ramsey (by decide) (by decide) first second
    rfl (by decide) rfl (by decide) depart

#print axioms ramsey79_from_departure
end Erdos556External.Odd39LayerProfiles
