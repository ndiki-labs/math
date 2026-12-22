module
import all OddFlexibleFirstDeparture
import all Odd46LateDeparture23
import all OddFlexibleProfiles45To46
import all Odd46HeadClosure
import all Odd46LateConnectivity
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamC93

open Erdos556 RamseyC9
set_option autoImplicit false
set_option maxRecDepth 32768

private theorem stock :
    ∀ s : Fin 370, 185≤s.val →
    56≤Odd46Ramp.minimumDegree 46 s.val ∧ s.val+23≤4*Odd46Ramp.minimumDegree 46 s.val := by
  decide +kernel

theorem departure : OddFlexibleTwoCuts.Departure 46 := by
  intro colour sym c absence dense
  obtain ⟨K⟩ := Odd46Ramp.recruit (by decide : 46≤46) colour sym c absence
    (Odd46Ramp.terminal.trans_le dense)
  by_cases first : K.vertices.length=184
  · have enough := K.above
    rw [show K.vertices.length=4*46 from first,Odd46Ramp.first] at enough
    exact OddFlexibleFirstDeparture.from_first_order (by decide : 37≤46) (by decide : 46≤61)
      colour sym c absence K.vertices K.distinct first (by omega)
  have low := K.lower
  have top := K.upper
  have later : 185≤K.vertices.length := by omega
  have both := stock ⟨K.vertices.length,by omega⟩ later
  apply Odd46LateDeparture23.from_family (by decide : 46≤46) (by decide : 46≤46)
    colour sym c absence K.vertices K.distinct later both.1 both.2 (K.minimum later)
  intro D few
  have small : D.ncard<27 := few
  by_cases head : K.vertices.length≤192
  · exact Odd46HeadClosure.connected (by decide : 46≤46) (by decide : 46≤46)
      colour sym c absence K later head D small
  exact Odd46LateConnectivity.connected_core (by decide : 46≤46) (by decide : 46≤46)
    colour sym c K (by omega) D small

theorem ramsey : RamseyProperty 93 369 :=
  OddFlexibleProfiles45To46.ramsey93_from_departure departure

theorem annexA : AnnexA 93 369 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r, IsCycleRamseyNumber 93 r ∧ r≤369 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC93
