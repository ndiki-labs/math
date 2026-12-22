module
import all OddFlexibleFirstDeparture
import all OddFlexibleProfiles50To53
import all OddFlexibleLateDeparture
import all Odd51HeadClosure
import all Odd51LateConnectivity
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamOdd103To105

open Erdos556 RamseyC9
set_option autoImplicit false
set_option maxRecDepth 32768

private def Stock (m : Nat) : Prop :=
  ∀ s : Fin (8*m+2), 4*m+1≤s.val →
    m+10≤Odd51Ramp.minimumDegree m s.val ∧ s.val+24≤4*Odd51Ramp.minimumDegree m s.val

private theorem stock {m : Nat} (lo : 51≤m) (hi : m≤52) : Stock m := by
  unfold Stock
  rcases (show m=51 ∨ m=52 by omega) with rfl|rfl <;> decide +kernel

theorem departure {m : Nat} (lo : 51≤m) (hi : m≤52) : OddFlexibleTwoCuts.Departure m := by
  intro colour sym c absence dense
  obtain ⟨K⟩ := Odd51Ramp.recruit lo colour sym c absence ((Odd51Ramp.terminal lo hi).trans_le dense)
  by_cases first : K.vertices.length=4*m
  · have enough := K.above
    rw [first,Odd51Ramp.first] at enough
    exact OddFlexibleFirstDeparture.from_first_order (by omega) (by omega)
      colour sym c absence K.vertices K.distinct first (by omega)
  have low := K.lower
  have top := K.upper
  have later : 4*m+1≤K.vertices.length := by omega
  have both := stock lo hi ⟨K.vertices.length,by omega⟩ later
  apply OddFlexibleLateDeparture.from_family (by omega) (by omega) colour sym c absence
    K.vertices K.distinct later both.1 both.2 (K.minimum later)
  intro D few
  by_cases head : K.vertices.length≤4*m+8
  · exact Odd51HeadClosure.connected lo hi colour sym c absence K later head D few
  exact Odd51LateConnectivity.connected_core lo hi colour sym c K (by omega) D few

theorem ramsey103 : RamseyProperty 103 409 :=
  OddFlexibleProfiles50To53.ramsey103_from_departure (departure (by decide) (by decide))

theorem annex103 : AnnexA 103 409 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey103

theorem least103 : ∃ r, IsCycleRamseyNumber 103 r ∧ r≤409 :=
  leastCycleRamseyOrder ramsey103

theorem ramsey105 : RamseyProperty 105 417 :=
  OddFlexibleProfiles50To53.ramsey105_from_departure (departure (by decide) (by decide))

theorem annex105 : AnnexA 105 417 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey105

theorem least105 : ∃ r, IsCycleRamseyNumber 105 r ∧ r≤417 :=
  leastCycleRamseyOrder ramsey105

#check @ramsey103
#check @annex103
#check @least103
#check @ramsey105
#check @annex105
#check @least105
#print axioms ramsey103
#print axioms annex103
#print axioms least103
#print axioms ramsey105
#print axioms annex105
#print axioms least105
end Erdos556External.TeamOdd103To105
