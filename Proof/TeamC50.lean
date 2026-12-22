module

import all TeamC50Ramsey
import all TeamC50Data

/-! Private Erdős #556 collaboration under Christian Hissibini.
Exact Ramsey statement and least-order consumer for length 50. -/
namespace Erdos556External.TeamC50

open Erdos556
set_option autoImplicit false

theorem ramsey : RamseyProperty 50 197 := by
  obtain ⟨schedule⟩ := TeamC50Data.profile
  exact TeamC50Ramsey.from_schedule schedule

theorem annexA : AnnexA 50 197 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 50 r ∧ r≤197 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order

end Erdos556External.TeamC50
