module

import all TeamC60Ramsey
import all TeamC60Data

/-! Private Erdős #556 collaboration under Christian Hissibini.
Exact Ramsey statement and least-order consumer for length 60. -/
namespace Erdos556External.TeamC60

open Erdos556
set_option autoImplicit false

theorem ramsey : RamseyProperty 60 237 := by
  obtain ⟨schedule⟩ := TeamC60Data.profile
  exact TeamC60Ramsey.from_schedule schedule

theorem annexA : AnnexA 60 237 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 60 r ∧ r≤237 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order

end Erdos556External.TeamC60
