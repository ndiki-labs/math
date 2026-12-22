module
import all TeamC36SeedPrelude

/-! Circumference bound for the two exceptional orders of C24. -/
namespace Erdos556External.TeamC24SeedPrelude

open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

export TeamC36SeedPrelude (NearQuarter BoolBipartite exists_terminal_induced)

private theorem small_block {s : Nat} (B : Graph s) (small : s ≤ 23) :
    2 * B.edgeCount ≤ 23 * (s - 1) := by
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
    (avoidLong : ¬ B.HasCycleAtLeast 24) : 2 * B.edgeCount ≤ 23 * (s - 1) := by
  by_cases small : s ≤ 23
  · exact small_block B small
  · have large : 24 ≤ s := by omega
    have cap := KopylovEven.kopylov_even (m := 12) B (by decide) large connected avoidLong
    have first : Nat.choose 13 2 = 78 := by decide
    have second : Nat.choose 22 2 = 231 := by decide
    rw [first, second, show s - 12 - 1 = s - 13 by omega,
      show s - 2 * 12 + 2 = s - 22 by omega] at cap
    change B.edgeCount ≤ max (78 + 11 * (s - 13)) (231 + 2 * (s - 22)) at cap
    by_cases ordering : 78 + 11 * (s - 13) ≤ 231 + 2 * (s - 22)
    · rw [max_eq_right ordering] at cap
      omega
    · rw [max_eq_left (by omega)] at cap
      omega

theorem long_cycle {n : Nat} (G : Graph n)
    (dense : 23 * (n - 1) < 2 * G.edgeCount) : G.HasCycleAtLeast 24 := by
  by_contra absent
  exact (Nat.not_lt_of_ge (TeamC36SeedPrelude.circumference_bound G (by decide) absent
    (fun _ B => connected_block_bound B))) dense

#print axioms long_cycle
end Erdos556External.TeamC24SeedPrelude
