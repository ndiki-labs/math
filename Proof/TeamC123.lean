module
import all Odd60ConditionalRamsey
import all Odd60HeadClosure
import all Odd61LateConnectivity
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamC123

open Erdos556 RamseyC9
set_option autoImplicit false

theorem connectivity : Odd60ConditionalRamsey.Connectivity 61 := by
  intro colour sym c absence K later _ D few
  by_cases head : K.vertices.length≤4*61+6
  · exact Odd60HeadClosure.connected (by decide) (by decide)
      colour sym c absence K later head D few
  exact Odd61LateConnectivity.connected_core colour sym c K (by omega) D few

theorem ramsey : RamseyProperty 123 489 :=
  Odd60ConditionalRamsey.ramsey123 connectivity

theorem annexA : AnnexA 123 489 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r, IsCycleRamseyNumber 123 r ∧ r≤489 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC123
