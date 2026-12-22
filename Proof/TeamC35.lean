module
import all C35Routes
import all C35Network
import all C35TriangleRoutes
import all C35Basis
import all C35Stops
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamC35
open Erdos556
set_option autoImplicit false

theorem ramsey : RamseyProperty 35 137 := by
  have start := TeamC35Assembly.departure (TeamC35Assembly.connect C35RankedConnectivity.late)
    (Odd17LateDeparture.from_family C35TriangleInterfaces.bipartite
      (Odd17CycleMixed.oracle (C35OrdinaryAdvance.ordinary C35OrdinaryShortDetours.short)
        C35TriangleInterfaces.triangle))
  have stop := C35Recruit.recruitment start
  refine C35Stops.from_stops (m:=17) rfl ?_ stop
  intro colour sym c free dense
  exact stop colour sym c free (Nat.le_trans (by decide) dense)

theorem annexA : AnnexA 35 137 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 35 r ∧ r≤137 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC35
