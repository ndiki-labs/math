module
import all OddGeneralCheckedTwoCuts

namespace Erdos556External.OddGeneralProfiles54To57

open Erdos556 RamseyC9 OddGeneralLayerSchedule OddGeneralTwoCuts
set_option autoImplicit false
set_option maxRecDepth 16384

def first54 : Profile :=
  ⟨54,31176,314,[251,283,304,314],
    by decide +kernel,by decide,by decide,by decide +kernel⟩

def second54 : Profile :=
  ⟨54,30661,312,[249,279,299,309,312],
    by decide +kernel,by decide,by decide,by decide +kernel⟩

theorem ramsey109_from_departure (depart : Departure 54) :
    RamseyProperty 109 433 :=
  OddGeneralCheckedTwoCuts.ramsey (by decide) (by decide) first54 second54
    rfl (by decide) rfl (by decide) depart

def first55 : Profile :=
  ⟨55,32340,323,[256,289,310,320,323],
    by decide +kernel,by decide,by decide,by decide +kernel⟩

def second55 : Profile :=
  ⟨55,31806,319,[253,284,305,315,319],
    by decide +kernel,by decide,by decide,by decide +kernel⟩

theorem ramsey111_from_departure (depart : Departure 55) :
    RamseyProperty 111 441 :=
  OddGeneralCheckedTwoCuts.ramsey (by decide) (by decide) first55 second55
    rfl (by decide) rfl (by decide) depart

def first56 : Profile :=
  ⟨56,33526,328,[260,293,315,325,328],
    by decide +kernel,by decide,by decide,by decide +kernel⟩

def second56 : Profile :=
  ⟨56,32973,324,[258,289,310,321,324],
    by decide +kernel,by decide,by decide,by decide +kernel⟩

theorem ramsey113_from_departure (depart : Departure 56) :
    RamseyProperty 113 449 :=
  OddGeneralCheckedTwoCuts.ramsey (by decide) (by decide) first56 second56
    rfl (by decide) rfl (by decide) depart

def first57 : Profile :=
  ⟨57,34732,335,[265,299,321,331,335],
    by decide +kernel,by decide,by decide,by decide +kernel⟩

def second57 : Profile :=
  ⟨57,34160,331,[263,295,316,327,331],
    by decide +kernel,by decide,by decide,by decide +kernel⟩

theorem ramsey115_from_departure (depart : Departure 57) :
    RamseyProperty 115 457 :=
  OddGeneralCheckedTwoCuts.ramsey (by decide) (by decide) first57 second57
    rfl (by decide) rfl (by decide) depart

#print axioms ramsey109_from_departure
#print axioms ramsey111_from_departure
#print axioms ramsey113_from_departure
#print axioms ramsey115_from_departure
end Erdos556External.OddGeneralProfiles54To57
