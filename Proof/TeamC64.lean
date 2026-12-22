module

import all TeamC64Ramsey
import all TeamC64Data

/-! Private Erdős #556 collaboration under Christian Hissibini.
Exact Ramsey statement and least-order consumer for length 64. -/
namespace Erdos556External.TeamC64

open Erdos556
set_option autoImplicit false

theorem ramsey : RamseyProperty 64 253 := by
  obtain ⟨schedule⟩ := TeamC64Data.profile
  exact TeamC64Ramsey.from_schedule schedule

theorem annexA : AnnexA 64 253 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 64 r ∧ r≤253 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order

end Erdos556External.TeamC64
