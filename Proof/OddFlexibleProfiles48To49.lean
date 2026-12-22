module
import all OddFlexibleCheckedTwoCuts

namespace Erdos556External.OddFlexibleProfiles48To49

open Erdos556 RamseyC9 OddGeneralLayerSchedule OddFlexibleTwoCuts
set_option autoImplicit false
set_option maxRecDepth 16384

def first48 : Profile :=
  ⟨48,24640,282,[223,252,271,279,282],
    by decide +kernel,by decide,by decide,by decide +kernel⟩

def second48 : Profile :=
  ⟨48,24229,278,[221,248,266,275,278],
    by decide +kernel,by decide,by decide,by decide +kernel⟩

theorem ramsey97_from_departure (depart : Departure 48) :
    RamseyProperty 97 385 :=
  OddFlexibleCheckedTwoCuts.ramsey (by decide) (by decide) first48 second48
    rfl (by decide) rfl (by decide) depart

def first49 : Profile :=
  ⟨49,25676,285,[228,257,276,285],
    by decide +kernel,by decide,by decide,by decide +kernel⟩

def second49 : Profile :=
  ⟨49,25248,283,[226,253,272,281,283],
    by decide +kernel,by decide,by decide,by decide +kernel⟩

theorem ramsey99_from_departure (depart : Departure 49) :
    RamseyProperty 99 393 :=
  OddFlexibleCheckedTwoCuts.ramsey (by decide) (by decide) first49 second49
    rfl (by decide) rfl (by decide) depart

#print axioms ramsey97_from_departure
#print axioms ramsey99_from_departure
end Erdos556External.OddFlexibleProfiles48To49
