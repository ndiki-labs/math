module
import all Odd59FirstDeparture
import all Odd59TwoCuts
import all Odd59HeadClosure
import all Odd59LateConnectivity
import all Odd59PostHeadMargin31
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamC119

open Erdos556 RamseyC9
set_option autoImplicit false
set_option maxRecDepth 16384

private theorem profile : ∀ s : Fin 474, 237≤s.val →
    69≤Odd59Ramp.minimumDegree 59 s.val ∧ s.val+31≤4*Odd59Ramp.minimumDegree 59 s.val := by
  decide +kernel

theorem departure : Odd59TwoCuts.Departure 59 := by
  intro colour sym c absence dense
  obtain ⟨K⟩ := Odd59Ramp.recruit (by decide : 59≤59) colour sym c absence
    (Odd59Ramp.terminal.trans_le dense)
  by_cases first : K.vertices.length=236
  · have enough := K.above
    rw [show K.vertices.length=4*59 from first,Odd59Ramp.first] at enough
    exact Odd59FirstDeparture.from_first_order (by decide : 59≤59) (by decide : 59≤59)
      colour sym c absence K.vertices K.distinct first (by omega)
  have low := K.lower
  have top := K.upper
  have later : 237≤K.vertices.length := by omega
  have both := profile ⟨K.vertices.length,by omega⟩ later
  apply Odd59PostHeadMargin31.from_connected_core (by decide : 59≤59) (by decide : 59≤59)
    colour sym c absence K later both.1 both.2
  intro D few
  by_cases head : K.vertices.length≤243
  · exact Odd59HeadClosure.connected (by decide : 59≤59) (by decide : 59≤59)
      colour sym c absence K later head D few
  exact Odd59LateConnectivity.connected_core colour sym c K (by omega) D few

theorem ramsey : RamseyProperty 119 473 :=
  Odd59TwoCuts.ramsey119_from_departure departure

theorem annexA : AnnexA 119 473 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r, IsCycleRamseyNumber 119 r ∧ r≤473 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC119
