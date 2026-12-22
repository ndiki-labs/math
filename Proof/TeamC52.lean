module

import all TeamC52Ramsey
import all TeamC52Data

/-! Private Erdős #556 collaboration under Christian Hissibini.
Exact Ramsey statement and least-order consumer for length 52. -/
namespace Erdos556External.TeamC52

open Erdos556
set_option autoImplicit false

theorem ramsey : RamseyProperty 52 205 := by
  obtain ⟨schedule⟩ := TeamC52Data.profile
  exact TeamC52Ramsey.from_schedule schedule

theorem annexA : AnnexA 52 205 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 52 r ∧ r≤205 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order

end Erdos556External.TeamC52
