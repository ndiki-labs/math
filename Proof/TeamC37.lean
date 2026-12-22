module
import all C37OrdinaryShortDetours
import all C37RankedConnectivity
import all C37TriangleInterfaces
import all C37MixedOracle
import all C37Recruit
import all C37Stops
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamC37
open Erdos556
set_option autoImplicit false

theorem ramsey : RamseyProperty 37 145 := by
  have start := TeamC37Assembly.departure (TeamC37Assembly.connect C37RankedConnectivity.late)
    (Odd18LateDeparture.from_family C37TriangleInterfaces.bipartite
      (Odd18CycleMixed.oracle (C37OrdinaryAdvance.ordinary C37OrdinaryShortDetours.short)
        C37TriangleInterfaces.triangle))
  have stop := C37Recruit.recruitment start
  refine C37Stops.from_stops (m:=18) rfl ?_ stop
  intro colour sym c free dense
  exact stop colour sym c free (Nat.le_trans (by decide) dense)

theorem annexA : AnnexA 37 145 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 37 r ∧ r≤145 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC37
