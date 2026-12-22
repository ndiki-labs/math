module
import all OddFlexibleCheckedTwoCuts

namespace Erdos556External.Odd40To41LayerProfiles

open Erdos556 RamseyC9 OddGeneralLayerSchedule OddFlexibleTwoCuts
set_option autoImplicit false
set_option maxRecDepth 16384

def first40 : Profile :=
  ⟨40,17120,231,[186, 210, 226, 231],
    by decide +kernel,by decide,by decide,by decide +kernel⟩

def second40 : Profile :=
  ⟨40,16829,231,[184, 207, 222, 229, 231],
    by decide +kernel,by decide,by decide,by decide +kernel⟩

theorem ramsey81_from_departure (depart : Departure 40) :
    RamseyProperty 81 321 :=
  OddFlexibleCheckedTwoCuts.ramsey (by decide) (by decide) first40 second40
    rfl (by decide) rfl (by decide) depart

#print axioms ramsey81_from_departure

def first41 : Profile :=
  ⟨41,17986,236,[190, 215, 231, 236],
    by decide +kernel,by decide,by decide,by decide +kernel⟩

def second41 : Profile :=
  ⟨41,17680,236,[189, 212, 227, 235, 236],
    by decide +kernel,by decide,by decide,by decide +kernel⟩

theorem ramsey83_from_departure (depart : Departure 41) :
    RamseyProperty 83 329 :=
  OddFlexibleCheckedTwoCuts.ramsey (by decide) (by decide) first41 second41
    rfl (by decide) rfl (by decide) depart

#print axioms ramsey83_from_departure

end Erdos556External.Odd40To41LayerProfiles
