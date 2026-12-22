module
import all Odd27OrdinaryConsumer
import all Odd27BipartiteBridge
import all Odd27Strong13ThreeDetour
import all Odd27Strong13FourDetour
import all Odd27Strong13FiveDetour
import all Odd27Strong13SixDetour
import all Odd27OrdinaryThreeDetour6
import all Odd27OrdinaryFourDetour6
import all Odd27OrdinaryFiveDetour6
import all Odd27OrdinarySixDetour6
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamC55
open Erdos556
set_option autoImplicit false

private theorem strong13 : Odd27OrdinaryConsumer.Strong13 := by
  intro V _ p δ q G minimum margin stock pLong roof qLow qHigh P Q fresh
  rcases (show q=3 ∨ q=4 ∨ q=5 ∨ q=6 by omega) with rfl|rfl|rfl|rfl
  · exact Odd27Strong13ThreeDetour.extend G minimum margin stock pLong roof P Q fresh
  · exact Odd27Strong13FourDetour.extend G minimum margin stock pLong roof P Q fresh
  · exact Odd27Strong13FiveDetour.extend G minimum margin stock pLong roof P Q fresh
  exact Odd27Strong13SixDetour.extend G minimum margin stock pLong roof P Q fresh

private theorem weak6 : Odd27OrdinaryConsumer.Weak6 := by
  intro V _ p δ q G minimum margin stock pLong roof qLow qHigh connected P Q fresh
  rcases (show q=3 ∨ q=4 ∨ q=5 ∨ q=6 by omega) with rfl|rfl|rfl|rfl
  · exact Odd27OrdinaryThreeDetour6.extend G minimum margin stock pLong roof connected P Q fresh
  · exact Odd27OrdinaryFourDetour6.extend G minimum margin stock pLong roof P Q fresh
  · exact Odd27OrdinaryFiveDetour6.extend G minimum margin stock pLong roof P Q fresh
  exact Odd27OrdinarySixDetour6.extend G minimum margin stock pLong roof P Q fresh

theorem ramsey : RamseyProperty 55 217 :=
  Odd27LateDeparture.ramsey Odd27BipartiteBridge.bipartite
    (Odd27CycleMixed.oracle (Odd27OrdinaryConsumer.ordinary strong13 weak6) Odd27TriangleDeparture.extend)

theorem annexA : AnnexA 55 217 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 55 r ∧ r≤217 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC55
