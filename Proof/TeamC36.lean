module
import all TeamC36AfterThree
import all C36SixDetourMechanics
import all C36SixHeavyExclusion
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamC36
open Erdos556
set_option autoImplicit false

private theorem six : TeamC36AfterThree.RemainingDetour := by
  intro V _ s d links p G minimum stock size margin plan budget weak slack network long roof P Q apart
  let surplus := 4*(d-1)-Fintype.card V
  have dense : Fintype.card V+surplus≤4*(d-1) := by dsimp [surplus];omega
  have floor : 5≤surplus := by dsimp [surplus];omega
  have credit : 34≤(d-1)+surplus := by simpa only [surplus,size] using budget.2.1
  exact C36SixDetourMechanics.extend C36SixHeavyExclusion.exclude G minimum dense floor stock
    credit long roof slack P Q apart

theorem ramsey : RamseyProperty 36 141 :=
  TeamC36AfterThree.ramsey_from_six six

theorem annexA : AnnexA 36 141 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 36 r ∧ r≤141 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC36
