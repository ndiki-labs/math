module
import all OddFlexibleCheckedTwoCuts

namespace Erdos556External.OddFlexibleProfiles45To46

open Erdos556 RamseyC9 OddGeneralLayerSchedule OddFlexibleTwoCuts
set_option autoImplicit false
set_option maxRecDepth 16384

def first45 : Profile :=
  ⟨45,21660,261,[209,236,254,261],
    by decide +kernel,by decide,by decide,by decide +kernel⟩

def second45 : Profile :=
  ⟨45,21296,261,[207,232,249,258,261],
    by decide +kernel,by decide,by decide,by decide +kernel⟩

theorem ramsey91_from_departure (depart : Departure 45) :
    RamseyProperty 91 361 :=
  OddFlexibleCheckedTwoCuts.ramsey (by decide) (by decide) first45 second45
    rfl (by decide) rfl (by decide) depart

def first46 : Profile :=
  ⟨46,22632,270,[214,241,259,267,270],
    by decide +kernel,by decide,by decide,by decide +kernel⟩

def second46 : Profile :=
  ⟨46,22253,266,[212,238,255,264,266],
    by decide +kernel,by decide,by decide,by decide +kernel⟩

theorem ramsey93_from_departure (depart : Departure 46) :
    RamseyProperty 93 369 :=
  OddFlexibleCheckedTwoCuts.ramsey (by decide) (by decide) first46 second46
    rfl (by decide) rfl (by decide) depart

#print axioms ramsey91_from_departure
#print axioms ramsey93_from_departure
end Erdos556External.OddFlexibleProfiles45To46
