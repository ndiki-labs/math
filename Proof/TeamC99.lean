module
import all OddFlexibleFirstDeparture
import all OddNarrowLateDeparture
import all OddFlexibleProfiles48To49
import all Odd49HeadClosure
import all Odd49LateConnectivity
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamC99

open Erdos556 RamseyC9
set_option autoImplicit false
set_option maxRecDepth 32768

private theorem stock :
    ∀ s : Fin 394, 197≤s.val →
    59≤Odd49Ramp.minimumDegree 49 s.val ∧ s.val+24≤4*Odd49Ramp.minimumDegree 49 s.val := by
  decide +kernel

theorem departure : OddFlexibleTwoCuts.Departure 49 := by
  intro colour sym c absence dense
  obtain ⟨K⟩ := Odd49Ramp.recruit (by decide : 49≤49) colour sym c absence
    (Odd49Ramp.terminal.trans_le dense)
  by_cases first : K.vertices.length=196
  · have enough := K.above
    rw [show K.vertices.length=4*49 from first,Odd49Ramp.first] at enough
    exact OddFlexibleFirstDeparture.from_first_order (by decide : 37≤49) (by decide : 49≤61)
      colour sym c absence K.vertices K.distinct first (by omega)
  have low := K.lower
  have top := K.upper
  have later : 197≤K.vertices.length := by omega
  have both := stock ⟨K.vertices.length,by omega⟩ later
  apply OddNarrowLateDeparture.from_family (by decide : 48≤49) (by decide : 49≤49)
    colour sym c absence K.vertices K.distinct later both.1 both.2 (K.minimum later)
  intro D few
  have small : D.ncard<29 := few
  by_cases head : K.vertices.length≤204
  · exact Odd49HeadClosure.connected (by decide : 49≤49) (by decide : 49≤49)
      colour sym c absence K later head D small
  exact Odd49LateConnectivity.connected_core (by decide : 49≤49) (by decide : 49≤49)
    colour sym c K (by omega) D small

theorem ramsey : RamseyProperty 99 393 :=
  OddFlexibleProfiles48To49.ramsey99_from_departure departure

theorem annexA : AnnexA 99 393 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r, IsCycleRamseyNumber 99 r ∧ r≤393 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC99
