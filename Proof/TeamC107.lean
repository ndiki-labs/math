module
import all OddFlexibleFirstDeparture
import all OddFlexibleLateDeparture
import all OddFlexibleProfiles50To53
import all Odd53HeadClosure
import all Odd53LateConnectivity
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamC107

open Erdos556 RamseyC9
set_option autoImplicit false
set_option maxRecDepth 32768

private theorem stock :
    ∀ s : Fin 426, 213≤s.val →
    63≤Odd53Ramp.minimumDegree 53 s.val ∧ s.val+24≤4*Odd53Ramp.minimumDegree 53 s.val := by
  decide +kernel

theorem departure : OddFlexibleTwoCuts.Departure 53 := by
  intro colour sym c absence dense
  obtain ⟨K⟩ := Odd53Ramp.recruit (by decide : 53≤53) colour sym c absence
    (Odd53Ramp.terminal.trans_le dense)
  by_cases first : K.vertices.length=212
  · have enough := K.above
    rw [show K.vertices.length=4*53 from first,Odd53Ramp.first] at enough
    exact OddFlexibleFirstDeparture.from_first_order (by decide : 37≤53) (by decide : 53≤61)
      colour sym c absence K.vertices K.distinct first (by omega)
  have low := K.lower
  have top := K.upper
  have later : 213≤K.vertices.length := by omega
  have both := stock ⟨K.vertices.length,by omega⟩ later
  apply OddFlexibleLateDeparture.from_family (by decide : 38≤53) (by decide : 53≤64)
    colour sym c absence K.vertices K.distinct later both.1 both.2 (K.minimum later)
  intro D few
  by_cases head : K.vertices.length≤220
  · exact Odd53HeadClosure.connected (by decide : 53≤53) (by decide : 53≤53)
      colour sym c absence K later head D few
  exact Odd53LateConnectivity.connected_core (by decide : 53≤53) (by decide : 53≤53)
    colour sym c K (by omega) D few

theorem ramsey : RamseyProperty 107 425 :=
  OddFlexibleProfiles50To53.ramsey107_from_departure departure

theorem annexA : AnnexA 107 425 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r, IsCycleRamseyNumber 107 r ∧ r≤425 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC107
