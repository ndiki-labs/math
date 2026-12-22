module
import all Erdos556.RamseyBridge
import all Odd32PaidRoutes

namespace Erdos556External.TeamC65
open Erdos556
set_option autoImplicit false

theorem ramsey : RamseyProperty 65 257 :=
  Odd32CycleMixed.ramsey Odd32PaidRoutes.extend

theorem annexA : AnnexA 65 257 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r, IsCycleRamseyNumber 65 r ∧ r≤257 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC65
