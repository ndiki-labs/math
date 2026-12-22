module
import all Master74Ramsey
import all Erdos556External.EvenAdaptiveProfileData37
import all Erdos556External.EvenAdaptiveProfileData38
import all Erdos556External.EvenAdaptiveProfileData39
import all Erdos556External.EvenAdaptiveProfileData40

/-! Christian Hissibini, private. The four reflected schedules supply the
degree and connectivity profile of the actual minimal induced colour graph. -/
namespace Erdos556External.Master74Range

open Erdos556
set_option autoImplicit false

private theorem schedule (k : Nat) (lower : 37≤k) (upper : k≤40) :
    Nonempty (EvenAdaptiveProfileRows.Schedule k) := by
  have cases : k=37 ∨ k=38 ∨ k=39 ∨ k=40 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact EvenAdaptiveProfileData37.profile
  · exact EvenAdaptiveProfileData38.profile
  · exact EvenAdaptiveProfileData39.profile
  · exact EvenAdaptiveProfileData40.profile

theorem annexA_extension (n : Nat) (lower : 74≤n) (upper : n≤80) (even : n%2=0) :
    AnnexA n (4*n-3) :=
  Master74Ramsey.annexA_from_schedule n lower even
    (schedule (n/2) (by omega) (by omega))

theorem ramsey_extension (n : Nat) (lower : 74≤n) (upper : n≤80) (even : n%2=0) :
    RamseyProperty n (4*n-3) :=
  (annexA_iff_ramseyProperty (by omega)).mp (annexA_extension n lower upper even)

theorem least_order (n : Nat) (lower : 74≤n) (upper : n≤80) (even : n%2=0) :
    ∃ r : Nat, IsCycleRamseyNumber n r ∧ r≤4*n-3 :=
  leastCycleRamseyOrder (ramsey_extension n lower upper even)

#print axioms ramsey_extension
#print axioms annexA_extension
#print axioms least_order

end Erdos556External.Master74Range
