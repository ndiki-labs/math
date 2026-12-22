module
import all TeamC95
import all TeamOdd97To99
import all TeamC101
import all TeamOdd103To105
import all TeamC107

/-! Christian Hissibini, private. A single entry point for the seven
consecutive odd lengths and their two canonical formulations. -/
namespace Erdos556External.Odd95107Unified

set_option autoImplicit false

private theorem cases (n : Nat) (lo : 95≤n) (hi : n≤107) (odd : n%2=1) :
    n=95 ∨ n=97 ∨ n=99 ∨ n=101 ∨ n=103 ∨ n=105 ∨ n=107 := by omega

theorem ramsey (n : Nat) (lo : 95≤n) (hi : n≤107) (odd : n%2=1) :
    Erdos556.RamseyProperty n (4*n-3) := by
  rcases cases n lo hi odd with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact TeamC95.ramsey
  · exact TeamOdd97To99.ramsey97
  · exact TeamOdd97To99.ramsey99
  · exact TeamC101.ramsey
  · exact TeamOdd103To105.ramsey103
  · exact TeamOdd103To105.ramsey105
  exact TeamC107.ramsey

theorem annexA (n : Nat) (lo : 95≤n) (hi : n≤107) (odd : n%2=1) :
    Erdos556.AnnexA n (4*n-3) := by
  rcases cases n lo hi odd with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact TeamC95.annexA
  · exact TeamOdd97To99.annex97
  · exact TeamOdd97To99.annex99
  · exact TeamC101.annexA
  · exact TeamOdd103To105.annex103
  · exact TeamOdd103To105.annex105
  exact TeamC107.annexA

theorem least_order (n : Nat) (lo : 95≤n) (hi : n≤107) (odd : n%2=1) :
    ∃ r : Nat,Erdos556.IsCycleRamseyNumber n r ∧ r≤4*n-3 := by
  rcases cases n lo hi odd with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact TeamC95.least_order
  · exact TeamOdd97To99.least97
  · exact TeamOdd97To99.least99
  · exact TeamC101.least_order
  · exact TeamOdd103To105.least103
  · exact TeamOdd103To105.least105
  exact TeamC107.least_order

#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.Odd95107Unified
