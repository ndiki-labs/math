module
import all OddFlexibleCheckedTwoCuts

namespace Erdos556External.Odd43LayerProfiles

open Erdos556 RamseyC9 OddGeneralLayerSchedule OddFlexibleTwoCuts
set_option autoImplicit false
set_option maxRecDepth 16384

def first : Profile :=
  ⟨43,19780,253,[200,226,243,250,253],
    by decide +kernel,by decide,by decide,by decide +kernel⟩

def second : Profile :=
  ⟨43,19446,249,[198,222,238,246,249],
    by decide +kernel,by decide,by decide,by decide +kernel⟩

theorem ramsey87_from_departure (depart : Departure 43) :
    RamseyProperty 87 345 :=
  OddFlexibleCheckedTwoCuts.ramsey (by decide) (by decide) first second
    rfl (by decide) rfl (by decide) depart

#print axioms ramsey87_from_departure
end Erdos556External.Odd43LayerProfiles
