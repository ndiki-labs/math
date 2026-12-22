module
import all Odd30CycleMixed
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamC61
open Erdos556
set_option autoImplicit false

theorem ramsey : RamseyProperty 61 241 :=
  Odd30LateDeparture.ramsey Odd30CycleMixed.bipartite Odd30CycleMixed.oracle

theorem annexA : AnnexA 61 241 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 61 r ∧ r≤241 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC61
