module
import all C33Routes
import all C33Network
import all C33TriangleRoutes
import all C33Contact
import all C33One
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamC33
open Erdos556
set_option autoImplicit false

theorem ramsey : RamseyProperty 33 129 := by
  apply C33One.solve
  exact TeamC33Assembly.departure C33Contact.early
    (TeamC33Assembly.connect C33RankedConnectivity.late)
    (Odd16LateDeparture.from_family C33TriangleInterfaces.bipartite
      (Odd16CycleMixed.oracle (C33OrdinaryAdvance.ordinary C33OrdinaryShortDetours.short)
        C33TriangleInterfaces.triangle))

theorem annexA : AnnexA 33 129 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 33 r ∧ r≤129 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC33
