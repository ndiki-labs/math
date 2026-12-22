module
import all C43OrdinaryShortDetours
import all C43RankedConnectivity
import all C43TriangleInterfaces
import all C43MixedOracle
import all C43LateDeparture
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamC43
open Erdos556
set_option autoImplicit false

theorem ramsey : RamseyProperty 43 169 :=
  Odd21LateDeparture.ramsey (TeamC43Assembly.connect C43RankedConnectivity.late)
    C43TriangleInterfaces.bipartite
    (Odd21CycleMixed.oracle (C43OrdinaryAdvance.ordinary C43OrdinaryShortDetours.short)
      C43TriangleInterfaces.triangle)

theorem annexA : AnnexA 43 169 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 43 r ∧ r≤169 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC43
