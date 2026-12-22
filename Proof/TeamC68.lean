module

import all TeamC68Ramsey
import all TeamC68Data

/-! Private Erdős #556 collaboration under Christian Hissibini.
Exact Ramsey statement and least-order consumer for length 68. -/
namespace Erdos556External.TeamC68

open Erdos556
set_option autoImplicit false

theorem ramsey : RamseyProperty 68 269 := by
  obtain ⟨schedule⟩ := TeamC68Data.profile
  exact TeamC68Ramsey.from_schedule schedule

theorem annexA : AnnexA 68 269 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 68 r ∧ r≤269 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order

end Erdos556External.TeamC68
