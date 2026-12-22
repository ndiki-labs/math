module
import all OddFlexibleCheckedTwoCuts

namespace Erdos556External.OddFlexibleProfiles50To53

open Erdos556 RamseyC9 OddGeneralLayerSchedule OddFlexibleTwoCuts
set_option autoImplicit false
set_option maxRecDepth 16384

def first50 : Profile :=
  ⟨50,26734,290,[232,262,281,290],
    by decide +kernel,by decide,by decide,by decide +kernel⟩

def second50 : Profile :=
  ⟨50,26289,290,[230,258,277,286,290],
    by decide +kernel,by decide,by decide,by decide +kernel⟩

theorem ramsey101_from_departure (depart : Departure 50) :
    RamseyProperty 101 401 :=
  OddFlexibleCheckedTwoCuts.ramsey (by decide) (by decide) first50 second50
    rfl (by decide) rfl (by decide) depart

def first51 : Profile :=
  ⟨51,27812,299,[237,267,287,296,299],
    by decide +kernel,by decide,by decide,by decide +kernel⟩

def second51 : Profile :=
  ⟨51,27350,295,[235,264,283,292,295],
    by decide +kernel,by decide,by decide,by decide +kernel⟩

theorem ramsey103_from_departure (depart : Departure 51) :
    RamseyProperty 103 409 :=
  OddFlexibleCheckedTwoCuts.ramsey (by decide) (by decide) first51 second51
    rfl (by decide) rfl (by decide) depart

def first52 : Profile :=
  ⟨52,28912,302,[242,273,293,302],
    by decide +kernel,by decide,by decide,by decide +kernel⟩

def second52 : Profile :=
  ⟨52,28433,302,[239,268,288,298,302],
    by decide +kernel,by decide,by decide,by decide +kernel⟩

theorem ramsey105_from_departure (depart : Departure 52) :
    RamseyProperty 105 417 :=
  OddFlexibleCheckedTwoCuts.ramsey (by decide) (by decide) first52 second52
    rfl (by decide) rfl (by decide) depart

def first53 : Profile :=
  ⟨53,30034,311,[246,278,298,308,311],
    by decide +kernel,by decide,by decide,by decide +kernel⟩

def second53 : Profile :=
  ⟨53,29536,307,[244,274,294,304,307],
    by decide +kernel,by decide,by decide,by decide +kernel⟩

theorem ramsey107_from_departure (depart : Departure 53) :
    RamseyProperty 107 425 :=
  OddFlexibleCheckedTwoCuts.ramsey (by decide) (by decide) first53 second53
    rfl (by decide) rfl (by decide) depart

#print axioms ramsey101_from_departure
#print axioms ramsey103_from_departure
#print axioms ramsey105_from_departure
#print axioms ramsey107_from_departure
end Erdos556External.OddFlexibleProfiles50To53
