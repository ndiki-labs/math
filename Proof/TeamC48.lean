module

import all TeamC48Ramsey
import all TeamC48Data
import all TeamC48SplitPaid
import all TeamC48Cap94
import all TeamC48Base

/-! Private Erdős #556 collaboration under Christian Hissibini.
Exact Ramsey statement and least-order consumer for length 48. -/
namespace Erdos556External.TeamC48

open Erdos556
set_option autoImplicit false

theorem ramsey : RamseyProperty 48 189 := by
  obtain ⟨schedule⟩ := TeamC48Data.profile
  exact TeamC48Ramsey.from_schedule TeamC48SplitPaid.engine TeamC48Cap94.exceptional_cap
    TeamC48Base.exceptional_cap schedule

theorem annexA : AnnexA 48 189 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 48 r ∧ r≤189 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order

end Erdos556External.TeamC48
