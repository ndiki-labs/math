module

import all TeamC72Ramsey
import all TeamC72Data

/-! Private Erdős #556 collaboration under Christian Hissibini.
Exact Ramsey statement and least-order consumer for length 72. -/
namespace Erdos556External.TeamC72

open Erdos556
set_option autoImplicit false

theorem ramsey : RamseyProperty 72 285 := by
  obtain ⟨schedule⟩ := TeamC72Data.profile
  exact TeamC72Ramsey.from_schedule schedule

theorem annexA : AnnexA 72 285 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 72 r ∧ r≤285 :=
  leastCycleRamseyOrder ramsey

#print axioms ramsey
#print axioms annexA
#print axioms least_order

end Erdos556External.TeamC72
