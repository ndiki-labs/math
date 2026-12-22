module
import all Odd26OrdinaryConsumer
import all Odd26BipartiteBridge
import all Odd26Strong11ThreeDetour
import all Odd26Strong11FourDetour
import all Odd26Strong11FiveDetour
import all Odd26Strong11SixDetour
import all Odd26ExpandedThreeDetour
import all OddWeightedSparseRecruitment
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamC53
open Erdos556
set_option autoImplicit false

private theorem strong : Odd26OrdinaryConsumer.Strong := by
  intro V _ p δ q G minimum margin stock pLong roof qLow qHigh P Q fresh
  rcases (show q=3 ∨ q=4 ∨ q=5 ∨ q=6 by omega) with rfl|rfl|rfl|rfl
  · exact Odd26Strong11ThreeDetour.extend G minimum margin (by omega) pLong roof P Q fresh
  · exact Odd26Strong11FourDetour.extend G minimum margin stock pLong roof P Q fresh
  · exact Odd26Strong11FiveDetour.extend G minimum margin stock pLong roof P Q fresh
  exact Odd26Strong11SixDetour.extend G minimum margin stock pLong roof P Q fresh

private theorem weakThree : Odd26OrdinaryConsumer.WeakThree := by
  intro V _ p δ surplus links G minimum margin floor stock payment pLong roof connected P Q fresh
  exact Odd26ExpandedThreeDetour.extend G minimum margin floor stock (by omega)
    (fun _=>by omega) payment pLong roof connected P Q fresh

theorem ramsey : RamseyProperty 53 209 :=
  Odd26LateDeparture.ramsey Odd26BipartiteBridge.bipartite
    (Odd26CycleMixed.oracle
      (Odd26OrdinaryConsumer.ordinary strong weakThree OddWeightedSparseRecruitment.recruit)
      Odd26TriangleDeparture7119.extend)

theorem annexA : AnnexA 53 209 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 53 r ∧ r≤209 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC53
