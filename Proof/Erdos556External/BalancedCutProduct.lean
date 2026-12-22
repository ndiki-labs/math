module
import Std

namespace Erdos556External.BalancedCutProduct

private theorem ordered (a b : Nat) (below : a ≤ b) : 4*(a*b) ≤ (a+b)*(a+b) := by
  obtain ⟨gap,rfl⟩ := Nat.exists_eq_add_of_le below
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc]
  rw [Nat.mul_comm gap a]
  omega

theorem product_cap (a b : Nat) : a*b ≤ (a+b)*(a+b)/4 := by
  have four : 4*(a*b) ≤ (a+b)*(a+b) := by
    by_cases below : a ≤ b
    · exact ordered a b below
    · have result := ordered b a (by omega)
      simpa only [Nat.mul_comm b a,Nat.add_comm b a] using result
  omega

#check product_cap
#print axioms product_cap

end Erdos556External.BalancedCutProduct
