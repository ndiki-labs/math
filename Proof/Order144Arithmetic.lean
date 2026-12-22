module
import Lean.Elab.Tactic.Omega

/-! Arithmetic for the exceptional induced order 144 of the C72 ramp.
The graph inequalities are hypotheses to a separate proof. -/
namespace Erdos556External.Order144Arithmetic

def rawJacksonCap (a : Nat) : Nat :=
  let b := 144-a
  let degree := max 36 ((a+3)/2)
  if a<36 then a*b else 35*a+(b-35)*(degree-1)

theorem jackson_rows : ∀ a : Fin 73, rawJacksonCap a ≤ 3853 := by decide +kernel

theorem jackson_cap {a b : Nat} (ordered : a≤b) (size : a+b=144) :
    (if a<36 then a*b else 35*a+(b-35)*(max 36 ((a+3)/2)-1)) ≤ 3853 := by
  have count := jackson_rows ⟨a, by omega⟩
  have same : 144-a=b := by omega
  simpa only [rawJacksonCap, same] using count

theorem three_capsFit {e : Nat}
    (bound : e≤3853 ∨ e≤5112 ∨ e≤5113) : e≤5120 := by omega

theorem terminal_margin : 3*13489 < 285*(285-1)/2 := by decide +kernel

/-- No extra loss of the near-quarter threshold when removing an exterior
vertex of degree at most half the previous order minus one. -/
theorem preserve_after_low_degree_deletion {n e removed rest : Nat} (positive : 1≤n)
    (dense : n*n+4<4*e) (small : 2*removed≤n) (account : e=rest+removed) :
    (n-1)*(n-1)+4<4*rest := by
  have equiv : n*n+1=(n-1)*(n-1)+2*n := by
    cases n with
    | zero => omega
    | succ n =>
      simp only [Nat.succ_sub_one, Nat.succ_mul, Nat.mul_succ]
      omega
  by_cases even : n%2=0
  · have divisible : n*n%4=0 := by
      rw [Nat.mul_mod]
      have choice : n%4=0 ∨ n%4=2 := by omega
      rcases choice with h|h <;> rw [h]
    omega
  omega

/-- The two endpoint bounds supplied by Kopylov for a block with
at least 72 vertices and no cycle of at least 72 vertices. -/
theorem kopylov_linear_branches {s : Nat} (large : 72≤s) :
    2*(666+35*(s-37)) ≤ 71*(s-1) ∧
    2*(2415+2*(s-70)) ≤ 71*(s-1) := by omega

#print axioms jackson_rows
#print axioms preserve_after_low_degree_deletion
#print axioms kopylov_linear_branches

end Erdos556External.Order144Arithmetic
