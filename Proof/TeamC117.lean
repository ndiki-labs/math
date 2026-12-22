module
import all Odd58FirstDeparture
import all Odd58TwoCuts
import all Odd58HeadClosure
import all Odd58LateConnectivity
import all Odd58PostHeadMargin30
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamC117

open Erdos556 RamseyC9
set_option autoImplicit false
set_option maxRecDepth 16384

private theorem profile : ∀ s : Fin 466, 233≤s.val →
    68≤Odd58Ramp.minimumDegree 58 s.val ∧ s.val+30≤4*Odd58Ramp.minimumDegree 58 s.val := by
  decide +kernel

theorem departure : Odd58TwoCuts.Departure 58 := by
  intro colour sym c absence dense
  obtain ⟨K⟩ := Odd58Ramp.recruit (by decide : 58≤58) colour sym c absence
    (Odd58Ramp.terminal.trans_le dense)
  by_cases first : K.vertices.length=232
  · have enough := K.above
    rw [show K.vertices.length=4*58 from first,Odd58Ramp.first] at enough
    exact Odd58FirstDeparture.from_first_order (by decide : 58≤58) (by decide : 58≤58)
      colour sym c absence K.vertices K.distinct first (by omega)
  have low := K.lower
  have top := K.upper
  have later : 233≤K.vertices.length := by omega
  have both := profile ⟨K.vertices.length,by omega⟩ later
  apply Odd58PostHeadMargin30.from_connected_core (by decide : 58≤58) (by decide : 58≤58)
    colour sym c absence K later both.1 both.2
  intro D few
  by_cases head : K.vertices.length≤239
  · exact Odd58HeadClosure.connected (by decide : 58≤58) (by decide : 58≤58)
      colour sym c absence K later head D few
  exact Odd58LateConnectivity.connected_core colour sym c K (by omega) D few

theorem ramsey : RamseyProperty 117 465 :=
  Odd58TwoCuts.ramsey117_from_departure departure

theorem annexA : AnnexA 117 465 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r, IsCycleRamseyNumber 117 r ∧ r≤465 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC117
