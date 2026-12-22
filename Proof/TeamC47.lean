module
import all C47OrdinaryShortDetours
import all C47RankedConnectivity
import all Odd23TriangleDeparture
import all Odd23BipartiteBridge
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamC47
open Erdos556
set_option autoImplicit false

theorem ramsey : RamseyProperty 47 185 :=
  Odd23LateDeparture.ramsey C47RankedConnectivity.connected Odd23BipartiteBridge.bipartite
    (Odd23CycleMixed.oracle (C47OrdinaryAdvance.ordinary C47OrdinaryShortDetours.short)
      Odd23TriangleDeparture.branch)

theorem annexA : AnnexA 47 185 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 47 r ∧ r≤185 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC47
