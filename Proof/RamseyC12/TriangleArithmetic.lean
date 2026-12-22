module
import all RamseyC12.Bounds

namespace RamseyC12

def triangleEdgeFloor (n : Nat) : Int := (ceiling n + 1 : Nat)
def completePairs (n : Nat) : Int := (n * (n - 1) / 2 : Nat)

/-- All ten terminal orders have a strictly positive scalar gap. -/
theorem triangle_gap_table : ∀ n : Fin 46, 36 ≤ n.val →
    21 * (n.val : Int) * completePairs n.val <
      4 * triangleEdgeFloor n.val * triangleEdgeFloor n.val +
      35 * (n.val : Int) * triangleEdgeFloor n.val := by decide

/-- Eliminate the scalar budgets after their graph-theoretic derivation.
The path theorem and the two graph-counting inequalities are not hidden here. -/
theorem triangle_budget_impossible (n : Fin 46) (lo : 36 ≤ n.val)
    (e S : Int) (he : triangleEdgeFloor n.val ≤ e)
    (hupper : 2 * S + 37 * e ≤ 21 * completePairs n.val)
    (hlower : 2 * (e * e) - (n.val : Int) * e ≤ (n.val : Int) * S) : False := by
  let order : Int := n.val
  let m := triangleEdgeFloor n.val
  let N := completePairs n.val
  have hn : 0 ≤ order := Int.natCast_nonneg _
  have hm : 0 ≤ m := Int.natCast_nonneg _
  have hh := Int.mul_le_mul_of_nonneg_left hupper hn
  have hu : 2 * (order * S) + 37 * (order * e) ≤ 21 * (order * N) := by
    simpa [order, N, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using hh
  have hl : 4 * (e * e) - 2 * (order * e) ≤ 2 * (order * S) := by
    have h := Int.mul_le_mul_of_nonneg_left hlower (by decide : (0 : Int) ≤ 2)
    simpa [order, Int.mul_sub, ← Int.mul_assoc] using h
  have hq : m * m ≤ e * e := Int.mul_le_mul he he hm (by omega)
  have hsq := Int.mul_le_mul_of_nonneg_left hq (by decide : (0 : Int) ≤ 4)
  have hlin : 35 * (order * m) ≤ 35 * (order * e) := by
    have h := Int.mul_le_mul_of_nonneg_left he (Int.mul_nonneg (by decide : (0 : Int) ≤ 35) hn)
    simpa [Int.mul_assoc] using h
  have gap := triangle_gap_table n lo
  change 21 * order * N < 4 * m * m + 35 * order * m at gap
  simp only [Int.mul_assoc] at gap
  omega

end RamseyC12
