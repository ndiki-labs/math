module
import all OddFlexibleFirstDeparture
import all OddFlexibleLateDeparture
import all OddFlexibleProfiles50To53
import all Odd50HeadClosure
import all Odd50LateConnectivity
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamC101

open Erdos556 RamseyC9
set_option autoImplicit false
set_option maxRecDepth 32768

private theorem stock :
    ∀ s : Fin 402, 201≤s.val →
    60≤Odd50Ramp.minimumDegree 50 s.val ∧ s.val+24≤4*Odd50Ramp.minimumDegree 50 s.val := by
  decide +kernel

theorem departure : OddFlexibleTwoCuts.Departure 50 := by
  intro colour sym c absence dense
  obtain ⟨K⟩ := Odd50Ramp.recruit (by decide : 50≤50) colour sym c absence
    (Odd50Ramp.terminal.trans_le dense)
  by_cases first : K.vertices.length=200
  · have enough := K.above
    rw [show K.vertices.length=4*50 from first,Odd50Ramp.first] at enough
    exact OddFlexibleFirstDeparture.from_first_order (by decide : 37≤50) (by decide : 50≤61)
      colour sym c absence K.vertices K.distinct first (by omega)
  have low := K.lower
  have top := K.upper
  have later : 201≤K.vertices.length := by omega
  have both := stock ⟨K.vertices.length,by omega⟩ later
  apply OddFlexibleLateDeparture.from_family (by decide : 38≤50) (by decide : 50≤64)
    colour sym c absence K.vertices K.distinct later both.1 both.2 (K.minimum later)
  intro D few
  by_cases head : K.vertices.length≤208
  · exact Odd50HeadClosure.connected (by decide : 50≤50) (by decide : 50≤50)
      colour sym c absence K later head D few
  exact Odd50LateConnectivity.connected_core (by decide : 50≤50) (by decide : 50≤50)
    colour sym c K (by omega) D few

theorem ramsey : RamseyProperty 101 401 :=
  OddFlexibleProfiles50To53.ramsey101_from_departure departure

theorem annexA : AnnexA 101 401 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r, IsCycleRamseyNumber 101 r ∧ r≤401 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC101
