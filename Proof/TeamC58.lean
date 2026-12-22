module

import all TeamC58Ramsey
import all TeamC58Data

/-! Private Erdős #556 collaboration under Christian Hissibini.
Exact Ramsey statement and least-order consumer for length 58. -/
namespace Erdos556External.TeamC58

open Erdos556
set_option autoImplicit false

theorem ramsey : RamseyProperty 58 229 := by
  obtain ⟨schedule⟩ := TeamC58Data.profile
  exact TeamC58Ramsey.from_schedule schedule

theorem annexA : AnnexA 58 229 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 58 r ∧ r≤229 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order

end Erdos556External.TeamC58
