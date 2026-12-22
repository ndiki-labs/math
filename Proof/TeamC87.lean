module
import all OddFlexibleFirstDeparture
import all Odd43LateDeparture21
import all Odd43LayerProfiles
import all Odd43HeadClosure
import all Odd43LateConnectivity
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamC87

open Erdos556 RamseyC9
set_option autoImplicit false
set_option maxRecDepth 32768

private theorem stock :
    ∀ s : Fin 346, 173≤s.val →
    52≤Odd43Ramp.minimumDegree 43 s.val ∧ s.val+21≤4*Odd43Ramp.minimumDegree 43 s.val := by
  decide +kernel

theorem departure : OddFlexibleTwoCuts.Departure 43 := by
  intro colour sym c absence dense
  obtain ⟨K⟩ := Odd43Ramp.recruit (by decide : 43≤43) colour sym c absence
    (Odd43Ramp.terminal.trans_le dense)
  by_cases first : K.vertices.length=172
  · have enough := K.above
    rw [show K.vertices.length=4*43 from first,Odd43Ramp.first] at enough
    exact OddFlexibleFirstDeparture.from_first_order (by decide : 37≤43) (by decide : 43≤61)
      colour sym c absence K.vertices K.distinct first (by omega)
  have low := K.lower
  have top := K.upper
  have later : 173≤K.vertices.length := by omega
  have both := stock ⟨K.vertices.length,by omega⟩ later
  apply Odd43LateDeparture21.from_family (by decide : 43≤43) (by decide : 43≤43)
    colour sym c absence K.vertices K.distinct later both.1 both.2 (K.minimum later)
  intro D few
  have small : D.ncard<26 := few
  by_cases head : K.vertices.length≤180
  · exact Odd43HeadClosure.connected (by decide : 43≤43) (by decide : 43≤43)
      colour sym c absence K later head D small
  exact Odd43LateConnectivity.connected_core (by decide : 43≤43) (by decide : 43≤43)
    colour sym c K (by omega) D small

theorem ramsey : RamseyProperty 87 345 :=
  Odd43LayerProfiles.ramsey87_from_departure departure

theorem annexA : AnnexA 87 345 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r, IsCycleRamseyNumber 87 r ∧ r≤345 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC87
