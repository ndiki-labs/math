module
import all OddFlexibleFirstDeparture
import all OddGeneralProfiles54To57
import all Odd54HeadClosure
import all Odd54LateConnectivity
import all Odd54PostHeadMargin24
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamOdd109To115

open Erdos556 RamseyC9
set_option autoImplicit false
set_option maxRecDepth 32768

private def Stock (m : Nat) : Prop :=
  ∀ s : Fin (8*m+2), 4*m+1≤s.val →
    m+10≤Odd54Ramp.minimumDegree m s.val ∧ s.val+24≤4*Odd54Ramp.minimumDegree m s.val

private theorem stock {m : Nat} (lo : 54≤m) (hi : m≤57) : Stock m := by
  unfold Stock
  have cases : m=54 ∨ m=55 ∨ m=56 ∨ m=57 := by omega
  rcases cases with rfl|rfl|rfl|rfl <;> decide +kernel

theorem departure {m : Nat} (lo : 54≤m) (hi : m≤57) : OddGeneralTwoCuts.Departure m := by
  intro colour sym c absence dense
  obtain ⟨K⟩ := Odd54Ramp.recruit lo colour sym c absence ((Odd54Ramp.terminal lo hi).trans_le dense)
  by_cases first : K.vertices.length=4*m
  · have enough := K.above
    rw [first,Odd54Ramp.first] at enough
    exact OddFlexibleFirstDeparture.from_first_order (by omega) (by omega)
      colour sym c absence K.vertices K.distinct first (by omega)
  have low := K.lower
  have top := K.upper
  have later : 4*m+1≤K.vertices.length := by omega
  have both := stock lo hi ⟨K.vertices.length,by omega⟩ later
  apply Odd54PostHeadMargin24.from_connected_core (by omega) hi colour sym c absence K later both.1 both.2
  intro D few
  by_cases head : K.vertices.length≤4*m+7
  · exact Odd54HeadClosure.connected lo hi colour sym c absence K later head D few
  exact Odd54LateConnectivity.connected_core lo hi colour sym c K (by omega) D few

theorem ramsey109 : RamseyProperty 109 433 :=
  OddGeneralProfiles54To57.ramsey109_from_departure (departure (by decide) (by decide))

theorem annex109 : AnnexA 109 433 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey109

theorem least109 : ∃ r, IsCycleRamseyNumber 109 r ∧ r≤433 :=
  leastCycleRamseyOrder ramsey109

#check @ramsey109
#check @annex109
#check @least109
#print axioms ramsey109
#print axioms annex109
#print axioms least109

theorem ramsey111 : RamseyProperty 111 441 :=
  OddGeneralProfiles54To57.ramsey111_from_departure (departure (by decide) (by decide))

theorem annex111 : AnnexA 111 441 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey111

theorem least111 : ∃ r, IsCycleRamseyNumber 111 r ∧ r≤441 :=
  leastCycleRamseyOrder ramsey111

#check @ramsey111
#check @annex111
#check @least111
#print axioms ramsey111
#print axioms annex111
#print axioms least111

theorem ramsey113 : RamseyProperty 113 449 :=
  OddGeneralProfiles54To57.ramsey113_from_departure (departure (by decide) (by decide))

theorem annex113 : AnnexA 113 449 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey113

theorem least113 : ∃ r, IsCycleRamseyNumber 113 r ∧ r≤449 :=
  leastCycleRamseyOrder ramsey113

#check @ramsey113
#check @annex113
#check @least113
#print axioms ramsey113
#print axioms annex113
#print axioms least113

theorem ramsey115 : RamseyProperty 115 457 :=
  OddGeneralProfiles54To57.ramsey115_from_departure (departure (by decide) (by decide))

theorem annex115 : AnnexA 115 457 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey115

theorem least115 : ∃ r, IsCycleRamseyNumber 115 r ∧ r≤457 :=
  leastCycleRamseyOrder ramsey115

#check @ramsey115
#check @annex115
#check @least115
#print axioms ramsey115
#print axioms annex115
#print axioms least115
end Erdos556External.TeamOdd109To115
