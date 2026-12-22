module
import all TeamC75Assembly
import all Odd37SixDetour

/-! Private Erdős #556 collaboration under Christian Hissibini.
The exact Ramsey statement and its two equivalent consumers at length 75. -/
namespace Erdos556External.TeamC75

open Erdos556
set_option autoImplicit false

theorem ramsey : RamseyProperty 75 297 :=
  TeamC75Assembly.ramsey Odd37SixDetour.extend

theorem annexA : AnnexA 75 297 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r, IsCycleRamseyNumber 75 r ∧ r≤297 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC75
