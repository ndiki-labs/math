module

import all TeamC54Ramsey
import all TeamC54Data

/-! Private Erdős #556 collaboration under Christian Hissibini.
Exact Ramsey statement and least-order consumer for length 54. -/
namespace Erdos556External.TeamC54

open Erdos556
set_option autoImplicit false

theorem ramsey : RamseyProperty 54 213 := by
  obtain ⟨schedule⟩ := TeamC54Data.profile
  exact TeamC54Ramsey.from_schedule schedule

theorem annexA : AnnexA 54 213 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 54 r ∧ r≤213 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order

end Erdos556External.TeamC54
