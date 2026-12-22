module
import all TeamC81
import all TeamC83

namespace Erdos556External.TeamOdd81To83

open Erdos556

theorem ramsey (n : Nat) (lower : 81≤n) (upper : n≤83) (odd : n%2=1) :
    RamseyProperty n (4*n-3) := by
  have choice : n=81 ∨ n=83 := by omega
  rcases choice with rfl|rfl
  · exact TeamC81.ramsey
  exact TeamC83.ramsey

theorem annexA (n : Nat) (lower : 81≤n) (upper : n≤83) (odd : n%2=1) :
    AnnexA n (4*n-3) :=
  (annexA_iff_ramseyProperty (by omega)).mpr (ramsey n lower upper odd)

theorem least_order (n : Nat) (lower : 81≤n) (upper : n≤83) (odd : n%2=1) :
    ∃ r, IsCycleRamseyNumber n r ∧ r≤4*n-3 :=
  leastCycleRamseyOrder (ramsey n lower upper odd)

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order

end Erdos556External.TeamOdd81To83
