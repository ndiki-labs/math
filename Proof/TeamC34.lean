module
import all TeamC34AfterFive
import all C34SixDetour
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamC34
open Erdos556
set_option autoImplicit false

private theorem six : TeamC34AfterFive.LastDetour := by
  intro V _ p δ surplus G minimum margin floor stock credit long roof slack P Q apart
  exact C34SixDetour.extend G minimum margin floor stock credit long roof slack P Q apart

theorem ramsey : RamseyProperty 34 133 :=
  TeamC34AfterFive.ramsey_from_six six

theorem annexA : AnnexA 34 133 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 34 r ∧ r≤133 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC34
