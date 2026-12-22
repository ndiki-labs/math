module
import all TeamC38Conditional
import all TeamC38Ordinary
import all C38FourDetour6

namespace Erdos556External.TeamC38
open Erdos556
set_option autoImplicit false

private theorem ordinaryClose : TeamC38Bicycle.Closer :=
  TeamC38Ordinary.close (@C38FourDetour6.extend)

theorem ramsey : RamseyProperty 38 149 := TeamC38Conditional.ramsey_of_detours ordinaryClose

theorem annexA : AnnexA 38 149 := TeamC38Conditional.annexA_of_detours ordinaryClose

theorem least_order : ∃ r : Nat,IsCycleRamseyNumber 38 r ∧ r≤149 :=
  TeamC38Conditional.least_order_of_detours ordinaryClose

#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC38
