module
import all TeamC85
import all TeamC87

/-! Christian Hissibini, private. The two exact odd cases below 89. -/
namespace Erdos556External.Odd8587Unified

set_option autoImplicit false

private theorem cases (n : Nat) (lo : 85 ≤ n) (hi : n ≤ 87) (odd : n % 2 = 1) :
    n = 85 ∨ n = 87 := by omega

theorem ramsey (n : Nat) (lo : 85 ≤ n) (hi : n ≤ 87) (odd : n % 2 = 1) :
    Erdos556.RamseyProperty n (4*n-3) := by
  rcases cases n lo hi odd with rfl | rfl
  · exact TeamC85.ramsey
  exact TeamC87.ramsey

theorem annexA (n : Nat) (lo : 85 ≤ n) (hi : n ≤ 87) (odd : n % 2 = 1) :
    Erdos556.AnnexA n (4*n-3) := by
  rcases cases n lo hi odd with rfl | rfl
  · exact TeamC85.annexA
  exact TeamC87.annexA

theorem least_order (n : Nat) (lo : 85 ≤ n) (hi : n ≤ 87) (odd : n % 2 = 1) :
    ∃ r : Nat, Erdos556.IsCycleRamseyNumber n r ∧ r ≤ 4*n-3 := by
  rcases cases n lo hi odd with rfl | rfl
  · exact TeamC85.least_order
  exact TeamC87.least_order

#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.Odd8587Unified
