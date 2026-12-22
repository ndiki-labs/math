module
import all OddFlexibleCheckedTwoCuts

namespace Erdos556External.Odd44LayerProfiles

open Erdos556 RamseyC9 OddGeneralLayerSchedule OddFlexibleTwoCuts
set_option autoImplicit false
set_option maxRecDepth 16384

def first : Profile :=
  ⟨44,20710,258,[204,230,247,255,258],
    by decide +kernel,by decide,by decide,by decide +kernel⟩

def second : Profile :=
  ⟨44,20361,254,[202,227,244,252,254],
    by decide +kernel,by decide,by decide,by decide +kernel⟩

theorem ramsey89_from_departure (depart : Departure 44) :
    RamseyProperty 89 353 :=
  OddFlexibleCheckedTwoCuts.ramsey (by decide) (by decide) first second
    rfl (by decide) rfl (by decide) depart

#print axioms ramsey89_from_departure
end Erdos556External.Odd44LayerProfiles
