module
import all TeamC54BlockSum
import all Order144Arithmetic
import all Erdos556External.KopylovEven

/-! Private Erdős #556 handoff under Christian Hissibini. Obtain a long
cycle in the order-107 branch. The main C₅₄ proof still needs the descent
and the exact-length cycle in the dense induced graph. -/
namespace Erdos556External.TeamC54LongCycle

open RamseyC9
set_option autoImplicit false

private theorem small_block {s : Nat} (B : Graph s) (small : s ≤ 53) :
    2 * B.edgeCount ≤ 53 * (s - 1) := by
  have sum := B.degree_sum (List.finRange s)
  rw [B.edgeCountIn_finRange] at sum
  have sumBound : ∀ names : List (Fin s),
      (names.map (B.degreeIn (List.finRange s))).sum ≤ names.length * (s - 1) := by
    intro names
    induction names with
    | nil => simp
    | cons v tail ih =>
      have member : v ∈ List.finRange s := by simp
      have deg := B.degreeIn_le_pred_length member
      rw [List.length_finRange] at deg
      simpa only [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul, Nat.add_comm]
        using Nat.add_le_add ih deg
  have bounded := sumBound (List.finRange s)
  rw [List.length_finRange] at bounded
  exact (show 2 * B.edgeCount ≤ s * (s - 1) by omega).trans
    (Nat.mul_le_mul_right (s - 1) small)

theorem connected_block_bound {s : Nat} (B : Graph s) (connected : B.IsTwoConnected)
    (avoidLong : ¬ B.HasCycleAtLeast 54) : 2 * B.edgeCount ≤ 53 * (s - 1) := by
  by_cases small : s ≤ 53
  · exact small_block B small
  · have large : 54 ≤ s := by omega
    have cap := KopylovEven.kopylov_even (m := 27) B (by decide) large connected avoidLong
    have first : Nat.choose 28 2 = 378 := by decide
    have second : Nat.choose 52 2 = 1326 := by decide
    rw [first, second, show s - 27 - 1 = s - 28 by omega,
      show s - 2 * 27 + 2 = s - 52 by omega] at cap
    change B.edgeCount ≤ max (378 + 26 * (s - 28)) (1326 + 2 * (s - 52)) at cap
    by_cases ordering : 378 + 26 * (s - 28) ≤ 1326 + 2 * (s - 52)
    · rw [max_eq_right ordering] at cap
      omega
    · rw [max_eq_left (by omega)] at cap
      omega

theorem exists_long_cycle (G : Graph 107) (dense : 2811 ≤ G.edgeCount) :
    G.HasCycleAtLeast 54 :=
  TeamC54BlockSum.long_cycle_at_order107 G dense (fun _ B => connected_block_bound B)

#check exists_long_cycle
#print axioms exists_long_cycle
end Erdos556External.TeamC54LongCycle
