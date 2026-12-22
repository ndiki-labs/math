module
import all OddFlexibleFirstDeparture
import all OddNarrowLateDeparture
import all OddFlexibleProfiles48To49
import all Odd48HeadClosure
import all Odd48LateConnectivity
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamC97

open Erdos556 RamseyC9
set_option autoImplicit false
set_option maxRecDepth 32768

private theorem stock :
    ∀ s : Fin 386, 193≤s.val →
    58≤Odd48Ramp.minimumDegree 48 s.val ∧ s.val+24≤4*Odd48Ramp.minimumDegree 48 s.val := by
  decide +kernel

theorem departure : OddFlexibleTwoCuts.Departure 48 := by
  intro colour sym c absence dense
  obtain ⟨K⟩ := Odd48Ramp.recruit (by decide : 48≤48) colour sym c absence
    (Odd48Ramp.terminal.trans_le dense)
  by_cases first : K.vertices.length=192
  · have enough := K.above
    rw [show K.vertices.length=4*48 from first,Odd48Ramp.first] at enough
    exact OddFlexibleFirstDeparture.from_first_order (by decide : 37≤48) (by decide : 48≤61)
      colour sym c absence K.vertices K.distinct first (by omega)
  have low := K.lower
  have top := K.upper
  have later : 193≤K.vertices.length := by omega
  have both := stock ⟨K.vertices.length,by omega⟩ later
  apply OddNarrowLateDeparture.from_family (by decide : 48≤48) (by decide : 48≤49)
    colour sym c absence K.vertices K.distinct later both.1 both.2 (K.minimum later)
  intro D few
  have small : D.ncard<27 := few
  by_cases head : K.vertices.length≤200
  · exact Odd48HeadClosure.connected (by decide : 48≤48) (by decide : 48≤48)
      colour sym c absence K later head D small
  exact Odd48LateConnectivity.connected_core (by decide : 48≤48) (by decide : 48≤48)
    colour sym c K (by omega) D small

theorem ramsey : RamseyProperty 97 385 :=
  OddFlexibleProfiles48To49.ramsey97_from_departure departure

theorem annexA : AnnexA 97 385 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r, IsCycleRamseyNumber 97 r ∧ r≤385 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC97
