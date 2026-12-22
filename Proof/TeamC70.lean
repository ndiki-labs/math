module

import all TeamC70Ramsey
import all TeamC70Data

/-! Private Erdős #556 collaboration under Christian Hissibini.
Exact Ramsey statement and least-order consumer for length 70. -/
namespace Erdos556External.TeamC70

open Erdos556
set_option autoImplicit false

theorem ramsey : RamseyProperty 70 277 := by
  obtain ⟨schedule⟩ := TeamC70Data.profile
  exact TeamC70Ramsey.from_schedule schedule

theorem annexA : AnnexA 70 277 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 70 r ∧ r≤277 :=
  leastCycleRamseyOrder ramsey

#print axioms ramsey
#print axioms annexA
#print axioms least_order

end Erdos556External.TeamC70
