module
import all TeamC57Partial
import all Odd28OrdinaryConsumers
import all Odd28StrongThreeDetour
import all Odd28StrongFourDetour
import all Odd28StrongFiveDetour
import all Odd28StrongSixDetour
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamC57

open Erdos556
set_option autoImplicit false

private theorem strong : Odd28OrdinaryConsumers.Strong := by
  intro V _ δ p q G minimum margin stock long roof low high P Q apart
  rcases (show q=3 ∨ q=4 ∨ q=5 ∨ q=6 by omega) with rfl|rfl|rfl|rfl
  · exact Odd28StrongThreeDetour.extend G minimum margin stock long roof P Q apart
  · exact Odd28StrongFourDetour.extend G minimum margin stock long roof P Q apart
  · exact Odd28StrongFiveDetour.extend G minimum margin stock long roof P Q apart
  exact Odd28StrongSixDetour.extend G minimum margin stock long roof P Q apart

theorem ramsey : RamseyProperty 57 225 :=
  TeamC57Partial.ramsey_from_routes Odd28OrdinaryConsumers.middle
    (Odd28OrdinaryConsumers.long strong)

theorem annexA : AnnexA 57 225 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 57 r ∧ r≤225 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order

end Erdos556External.TeamC57
