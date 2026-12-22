module
import all TeamC89
import all TeamC91
import all TeamC93

/-! Christian Hissibini, private. The three exact odd cases below 95. -/
namespace Erdos556External.Odd8993Unified

set_option autoImplicit false

private theorem cases (n : Nat) (lo : 89 ≤ n) (hi : n ≤ 93) (odd : n % 2 = 1) :
    n = 89 ∨ n = 91 ∨ n = 93 := by omega

theorem ramsey (n : Nat) (lo : 89 ≤ n) (hi : n ≤ 93) (odd : n % 2 = 1) :
    Erdos556.RamseyProperty n (4*n-3) := by
  rcases cases n lo hi odd with rfl | rfl | rfl
  · exact TeamC89.ramsey
  · exact TeamC91.ramsey
  exact TeamC93.ramsey

theorem annexA (n : Nat) (lo : 89 ≤ n) (hi : n ≤ 93) (odd : n % 2 = 1) :
    Erdos556.AnnexA n (4*n-3) := by
  rcases cases n lo hi odd with rfl | rfl | rfl
  · exact TeamC89.annexA
  · exact TeamC91.annexA
  exact TeamC93.annexA

theorem least_order (n : Nat) (lo : 89 ≤ n) (hi : n ≤ 93) (odd : n % 2 = 1) :
    ∃ r : Nat, Erdos556.IsCycleRamseyNumber n r ∧ r ≤ 4*n-3 := by
  rcases cases n lo hi odd with rfl | rfl | rfl
  · exact TeamC89.least_order
  · exact TeamC91.least_order
  exact TeamC93.least_order

#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.Odd8993Unified
