module
import all TeamC36SeedPrelude

/-! Circumference bound for the two exceptional orders of C34. -/
namespace Erdos556External.TeamC34SeedPrelude

open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

export TeamC36SeedPrelude (NearQuarter BoolBipartite exists_terminal_induced)

private theorem small_block {s : Nat} (B : Graph s) (small : s ≤ 33) :
    2 * B.edgeCount ≤ 33 * (s - 1) := by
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
    (avoidLong : ¬ B.HasCycleAtLeast 34) : 2 * B.edgeCount ≤ 33 * (s - 1) := by
  by_cases small : s ≤ 33
  · exact small_block B small
  · have large : 34 ≤ s := by omega
    have cap := KopylovEven.kopylov_even (m := 17) B (by decide) large connected avoidLong
    have first : Nat.choose 18 2 = 153 := by decide
    have second : Nat.choose 32 2 = 496 := by decide
    rw [first, second, show s - 17 - 1 = s - 18 by omega,
      show s - 2 * 17 + 2 = s - 32 by omega] at cap
    change B.edgeCount ≤ max (153 + 16 * (s - 18)) (496 + 2 * (s - 32)) at cap
    by_cases ordering : 153 + 16 * (s - 18) ≤ 496 + 2 * (s - 32)
    · rw [max_eq_right ordering] at cap
      omega
    · rw [max_eq_left (by omega)] at cap
      omega

theorem long_cycle {n : Nat} (G : Graph n)
    (dense : 33 * (n - 1) < 2 * G.edgeCount) : G.HasCycleAtLeast 34 := by
  by_contra absent
  exact (Nat.not_lt_of_ge (TeamC36SeedPrelude.circumference_bound G (by decide) absent
    (fun _ B => connected_block_bound B))) dense

#print axioms long_cycle
end Erdos556External.TeamC34SeedPrelude
