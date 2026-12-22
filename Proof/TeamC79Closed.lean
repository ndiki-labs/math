module
import all TeamC79
import all Odd39FiveDetour
import all Odd39SixDetour

namespace Erdos556External.TeamC79Closed

open Erdos556
set_option autoImplicit false

theorem short : Odd39CloseDetour16.ShortDetours := by
  intro V _ δ p q G minimum density long modes P Q apart
  rcases modes with rfl|rfl
  · exact Odd39FiveDetour.extend G minimum density long P Q apart
  exact Odd39SixDetour.extend G minimum density long P Q apart

theorem ramsey : RamseyProperty 79 313 :=
  TeamC79.ramsey short

theorem annexA : AnnexA 79 313 :=
  TeamC79.annexA short

theorem least_order : ∃ r, IsCycleRamseyNumber 79 r ∧ r≤313 :=
  TeamC79.least_order short

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC79Closed
