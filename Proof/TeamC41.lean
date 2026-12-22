module
import all C41OrdinaryShortDetours
import all C41RankedConnectivity
import all C41TriangleInterfaces
import all C41MixedOracle
import all C41LateDeparture
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamC41
open Erdos556
set_option autoImplicit false

theorem ramsey : RamseyProperty 41 161 :=
  Odd20LateDeparture.ramsey (TeamC41Assembly.connect C41RankedConnectivity.late)
    C41TriangleInterfaces.bipartite
    (Odd20CycleMixed.oracle (C41OrdinaryAdvance.ordinary C41OrdinaryShortDetours.short)
      C41TriangleInterfaces.triangle)

theorem annexA : AnnexA 41 161 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 41 r ∧ r≤161 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC41
