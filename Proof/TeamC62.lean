module

import all TeamC62Ramsey
import all TeamC62Data

/-! Private Erdős #556 collaboration under Christian Hissibini.
Exact Ramsey statement and least-order consumer for length 62. -/
namespace Erdos556External.TeamC62

open Erdos556
set_option autoImplicit false

theorem ramsey : RamseyProperty 62 245 := by
  obtain ⟨schedule⟩ := TeamC62Data.profile
  exact TeamC62Ramsey.from_schedule schedule

theorem annexA : AnnexA 62 245 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 62 r ∧ r≤245 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order

end Erdos556External.TeamC62
