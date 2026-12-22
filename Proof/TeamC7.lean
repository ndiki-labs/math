module
import all C7TeamClosure
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamC7
open Erdos556
set_option autoImplicit false

theorem ramsey : RamseyProperty 7 25 := C7TeamClosure.ramsey

theorem annexA : AnnexA 7 25 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 7 r ∧ r≤25 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC7
