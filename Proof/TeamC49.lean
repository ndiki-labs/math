module
import all Odd24OrdinaryConsumer
import all AuditC49Triangle
import all Odd24Strong11ThreeDetour
import all Odd24Strong11FourDetour
import all Odd24Strong11FiveDetour
import all Odd24Strong11SixDetour
import all Odd24ExpandedThreeDetour
import all OddWeightedSparseRecruitment
import all TeamC49RankedConnectivity
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamC49
open Erdos556
set_option autoImplicit false

private theorem strong : Odd24OrdinaryConsumer.Strong := by
  intro V _ p δ q G minimum margin stock pLong roof qLow qHigh P Q fresh
  rcases (show q=3 ∨ q=4 ∨ q=5 ∨ q=6 by omega) with rfl|rfl|rfl|rfl
  · exact Odd24Strong11ThreeDetour.extend G minimum margin (by omega) pLong (by omega) P Q fresh
  · exact Odd24Strong11FourDetour.extend G minimum margin stock pLong roof P Q fresh
  · exact Odd24Strong11FiveDetour.extend G minimum margin stock pLong roof P Q fresh
  exact Odd24Strong11SixDetour.extend G minimum margin stock pLong roof P Q fresh

private theorem weakThree : Odd24OrdinaryConsumer.WeakThree := by
  intro V _ p δ surplus links G minimum margin floor stock payment pLong roof connected P Q fresh
  exact Odd24ExpandedThreeDetour.extend G minimum margin floor stock (by omega)
    (fun _=>by omega) payment pLong roof connected P Q fresh

theorem ramsey : RamseyProperty 49 193 :=
  Odd24LateDeparture.ramsey TeamC49RankedConnectivity.connected Odd24TriangleAudit.bipartite
    (Odd24CycleMixed.oracle
      (Odd24OrdinaryConsumer.ordinary strong weakThree OddWeightedSparseRecruitment.recruit)
      Odd24TriangleAudit.triangle)

theorem annexA : AnnexA 49 193 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 49 r ∧ r≤193 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC49
