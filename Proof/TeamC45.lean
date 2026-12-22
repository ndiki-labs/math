module
import all C45OrdinaryShortDetours
import all C45RankedConnectivity
import all C45TriangleFinal
import all C45MixedOracle
import all C45LateDeparture
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamC45
open Erdos556
set_option autoImplicit false

theorem ramsey : RamseyProperty 45 177 :=
  Odd22LateDeparture.ramsey (TeamC45Assembly.connect C45RankedConnectivity.late)
    C45TriangleFinal.bipartite
    (Odd22CycleMixed.oracle (C45OrdinaryAdvance.ordinary C45OrdinaryShortDetours.short)
      C45TriangleFinal.triangle)

theorem annexA : AnnexA 45 177 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 45 r ∧ r≤177 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC45
