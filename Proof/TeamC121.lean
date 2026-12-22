module
import all Odd60ConditionalRamsey
import all Odd60HeadClosure
import all Odd60LateDeparture
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamC121

open Erdos556 RamseyC9
set_option autoImplicit false

theorem connectivity : Odd60ConditionalRamsey.Connectivity 60 := by
  intro colour sym c absence K later _ D few
  by_cases head : K.vertices.length≤4*60+6
  · exact Odd60HeadClosure.connected (by decide) (by decide)
      colour sym c absence K later head D few
  exact Odd60LateConnectivity.connected_core colour sym c K (by omega) D few

theorem reduced_departure : Odd60ConditionalRamsey.ReducedDeparture 60 := by
  intro colour sym c absence K _ reduced
  have late : 247≤K.vertices.length := by
    obtain ⟨_,_,range | range⟩ := reduced <;> omega
  exact Odd60LateDeparture.from_late_core colour sym c absence K late

theorem ramsey : RamseyProperty 121 481 :=
  Odd60ConditionalRamsey.ramsey121 connectivity reduced_departure

theorem annexA : AnnexA 121 481 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r, IsCycleRamseyNumber 121 r ∧ r≤481 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC121
