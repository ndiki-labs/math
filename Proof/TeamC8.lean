module
import all C8OrderTwentyNine

/-! Private Erdős #556 proof by Christian Hissibini and collaborators. -/
namespace Erdos556External.TeamC8
open Erdos556
set_option autoImplicit false

theorem ramsey : RamseyProperty 8 29 :=
  C8OrderTwentyNine.ramsey

theorem annexA : AnnexA 8 29 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 8 r ∧ r ≤ 29 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC8
