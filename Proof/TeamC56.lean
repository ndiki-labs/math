module

import all TeamC56Ramsey
import all TeamC56Data

/-! Private Erdős #556 collaboration under Christian Hissibini.
Exact Ramsey statement and least-order consumer for length 56. -/
namespace Erdos556External.TeamC56

open Erdos556
set_option autoImplicit false

theorem ramsey : RamseyProperty 56 221 := by
  obtain ⟨schedule⟩ := TeamC56Data.profile
  exact TeamC56Ramsey.from_schedule schedule

theorem annexA : AnnexA 56 221 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 56 r ∧ r≤221 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order

end Erdos556External.TeamC56
