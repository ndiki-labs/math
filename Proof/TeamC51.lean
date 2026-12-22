module
import all Odd25OrdinaryConsumer
import all Odd25BipartiteBridge
import all Odd26Strong11ThreeDetour
import all Odd25Strong11FourDetour
import all Odd25Strong11FiveDetour
import all Odd25Strong11SixDetour
import all Odd25ExpandedThreeDetour
import all OddWeightedSparseRecruitment
import all TeamC51RankedConnectivity
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamC51
open Erdos556
set_option autoImplicit false

private theorem strong : Odd25OrdinaryConsumer.Strong := by
  intro V _ p δ q G minimum margin stock pLong roof qLow qHigh P Q fresh
  rcases (show q=3 ∨ q=4 ∨ q=5 ∨ q=6 by omega) with rfl|rfl|rfl|rfl
  · exact Odd26Strong11ThreeDetour.extend G minimum margin (by omega) pLong (by omega) P Q fresh
  · exact Odd25Strong11FourDetour.extend G minimum margin stock pLong roof P Q fresh
  · exact Odd25Strong11FiveDetour.extend G minimum margin stock pLong roof P Q fresh
  exact Odd25Strong11SixDetour.extend G minimum margin stock pLong roof P Q fresh

private theorem weakThree : Odd25OrdinaryConsumer.WeakThree := by
  intro V _ p δ surplus links G minimum margin floor stock payment pLong roof connected P Q fresh
  exact Odd25ExpandedThreeDetour.extend G minimum margin floor stock (by omega)
    (fun _=>by omega) payment pLong roof connected P Q fresh

theorem ramsey : RamseyProperty 51 201 :=
  Odd25LateDeparture.ramsey TeamC51RankedConnectivity.connected Odd25BipartiteBridge.bipartite
    (Odd25CycleMixed.oracle
      (Odd25OrdinaryConsumer.ordinary strong weakThree OddWeightedSparseRecruitment.recruit)
      Odd25TriangleDeparture.extend)

theorem annexA : AnnexA 51 201 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 51 r ∧ r≤201 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC51
