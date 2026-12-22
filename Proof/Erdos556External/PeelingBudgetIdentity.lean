module
import all RamseyC9.DegreePeeling

/-! Private #556, Christian Hissibini.
Faithfulness of the accepted recursive peeling budget to the exact
r*n - binomial(r+1,2) used in r85 coupled-order recruitment. This proves
the formula for arbitrary r,n in its stated range, not by sampled output.
-/
namespace Erdos556External.PeelingBudgetIdentity

def triangle : Nat → Nat
  | 0 => 0
  | n+1 => triangle n+n

theorem triangle_twice (n : Nat) : 2*triangle n+n=n*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [triangle,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
    omega

theorem budget_below (r n : Nat) (below : n ≤ r+1) : RamseyC9.deletionBudget r n=triangle n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [RamseyC9.deletionBudget,Nat.min_eq_right (by omega),ih (by omega)]
    rfl

theorem budget_twice (r n : Nat) (large : r ≤ n) :
    2*RamseyC9.deletionBudget r n+r*(r+1)=2*(r*n) := by
  induction n with
  | zero =>
    have zero : r=0 := by omega
    simp [zero,RamseyC9.deletionBudget]
  | succ n ih =>
    by_cases before : r ≤ n
    · rw [RamseyC9.deletionBudget,Nat.min_eq_left before]
      have previous := ih before
      simp only [Nat.mul_add,Nat.mul_succ,Nat.mul_one] at previous ⊢
      omega
    · have same : r=n+1 := by omega
      have triangleBound := triangle_twice r
      rw [budget_below r (n+1) (by omega),← same,Nat.mul_succ]
      omega

theorem budget_formula (r n : Nat) (large : r ≤ n) :
    RamseyC9.deletionBudget r n=r*n-(r*(r+1))/2 := by
  have identity := budget_twice r n large
  omega

#check triangle_twice
#print axioms triangle_twice
#check budget_below
#print axioms budget_below
#check budget_twice
#print axioms budget_twice
#check budget_formula
#print axioms budget_formula

end Erdos556External.PeelingBudgetIdentity
