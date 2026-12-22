module
import all TeamC69Short
import all Odd34SixDetour

namespace Erdos556External.TeamC69

open Erdos556
set_option autoImplicit false

theorem ramsey : RamseyProperty 69 273 :=
  TeamC69Short.ramsey_from_ordinary_six Odd34SixDetour.extend

theorem annexA : AnnexA 69 273 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r, IsCycleRamseyNumber 69 r ∧ r≤273 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC69
