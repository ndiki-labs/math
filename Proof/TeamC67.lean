module
import all Erdos556.RamseyBridge
import all TeamC67Prepared
import all Odd33SixDetour
import all OddPathNine11

namespace Erdos556External.TeamC67
open Erdos556
set_option autoImplicit false

theorem ramsey : RamseyProperty 67 265 :=
  TeamC67Prepared.ramsey Odd33SixDetour.extend OddPathNine11.extend

theorem annexA : AnnexA 67 265 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r, IsCycleRamseyNumber 67 r ∧ r≤265 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC67
