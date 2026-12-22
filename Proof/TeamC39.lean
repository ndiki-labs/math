module
import all C39OrdinaryShortDetours
import all C39RankedConnectivity
import all C39TriangleInterfaces
import all C39MixedOracle
import all C39LateDeparture
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamC39
open Erdos556
set_option autoImplicit false

theorem ramsey : RamseyProperty 39 153 :=
  Odd19LateDeparture.ramsey (TeamC39Assembly.connect C39RankedConnectivity.late)
    C39TriangleInterfaces.bipartite
    (Odd19CycleMixed.oracle (C39OrdinaryAdvance.ordinary C39OrdinaryShortDetours.short)
      C39TriangleInterfaces.triangle)

theorem annexA : AnnexA 39 153 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 39 r ∧ r≤153 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC39
