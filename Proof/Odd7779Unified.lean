module
import all TeamC77
import all TeamC79Closed

/-! Christian Hissibini, private. The two exact odd cases below 81. -/
namespace Erdos556External.Odd7779Unified

set_option autoImplicit false

private theorem cases (n : Nat) (lo : 77 ≤ n) (hi : n ≤ 79) (odd : n % 2 = 1) :
    n = 77 ∨ n = 79 := by omega

theorem ramsey (n : Nat) (lo : 77 ≤ n) (hi : n ≤ 79) (odd : n % 2 = 1) :
    Erdos556.RamseyProperty n (4*n-3) := by
  rcases cases n lo hi odd with rfl | rfl
  · exact TeamC77.ramsey
  exact TeamC79Closed.ramsey

theorem annexA (n : Nat) (lo : 77 ≤ n) (hi : n ≤ 79) (odd : n % 2 = 1) :
    Erdos556.AnnexA n (4*n-3) := by
  rcases cases n lo hi odd with rfl | rfl
  · exact TeamC77.annexA
  exact TeamC79Closed.annexA

theorem least_order (n : Nat) (lo : 77 ≤ n) (hi : n ≤ 79) (odd : n % 2 = 1) :
    ∃ r : Nat, Erdos556.IsCycleRamseyNumber n r ∧ r ≤ 4*n-3 := by
  rcases cases n lo hi odd with rfl | rfl
  · exact TeamC77.least_order
  exact TeamC79Closed.least_order

#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.Odd7779Unified
