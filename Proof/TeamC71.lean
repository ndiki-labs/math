module
import all TeamC71Short
import all Odd35TriangleSixFinish11

namespace Erdos556External.TeamC71

open Erdos556
set_option autoImplicit false

theorem ramsey : RamseyProperty 71 281 :=
  TeamC71Short.ramsey_from_triangle_six Odd35TriangleSixFinish11.extend

theorem annexA : AnnexA 71 281 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r, IsCycleRamseyNumber 71 r ∧ r≤281 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC71
