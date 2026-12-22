module
import all OddFlexibleFirstDeparture
import all Odd44LateDeparture22
import all Odd44LayerProfiles
import all Odd44HeadClosure
import all Odd44LateConnectivity
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamC89

open Erdos556 RamseyC9
set_option autoImplicit false
set_option maxRecDepth 32768

private theorem stock :
    ∀ s : Fin 354, 177≤s.val →
    53≤Odd44Ramp.minimumDegree 44 s.val ∧ s.val+22≤4*Odd44Ramp.minimumDegree 44 s.val := by
  decide +kernel

theorem departure : OddFlexibleTwoCuts.Departure 44 := by
  intro colour sym c absence dense
  obtain ⟨K⟩ := Odd44Ramp.recruit (by decide : 44≤44) colour sym c absence
    (Odd44Ramp.terminal.trans_le dense)
  by_cases first : K.vertices.length=176
  · have enough := K.above
    rw [show K.vertices.length=4*44 from first,Odd44Ramp.first] at enough
    exact OddFlexibleFirstDeparture.from_first_order (by decide : 37≤44) (by decide : 44≤61)
      colour sym c absence K.vertices K.distinct first (by omega)
  have low := K.lower
  have top := K.upper
  have later : 177≤K.vertices.length := by omega
  have both := stock ⟨K.vertices.length,by omega⟩ later
  apply Odd44LateDeparture22.from_family (by decide : 44≤44) (by decide : 44≤44)
    colour sym c absence K.vertices K.distinct later both.1 both.2 (K.minimum later)
  intro D few
  have small : D.ncard<26 := few
  by_cases head : K.vertices.length≤184
  · exact Odd44HeadClosure.connected (by decide : 44≤44) (by decide : 44≤44)
      colour sym c absence K later head D small
  exact Odd44LateConnectivity.connected_core (by decide : 44≤44) (by decide : 44≤44)
    colour sym c K (by omega) D small

theorem ramsey : RamseyProperty 89 353 :=
  Odd44LayerProfiles.ramsey89_from_departure departure

theorem annexA : AnnexA 89 353 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r, IsCycleRamseyNumber 89 r ∧ r≤353 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC89
