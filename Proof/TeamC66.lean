module

import all TeamC66Ramsey
import all TeamC66Data

/-! Private Erdős #556 collaboration under Christian Hissibini.
Exact Ramsey statement and least-order consumer for length 66. -/
namespace Erdos556External.TeamC66

open Erdos556
set_option autoImplicit false

theorem ramsey : RamseyProperty 66 261 := by
  obtain ⟨schedule⟩ := TeamC66Data.profile
  exact TeamC66Ramsey.from_schedule schedule

theorem annexA : AnnexA 66 261 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 66 r ∧ r≤261 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order

end Erdos556External.TeamC66
