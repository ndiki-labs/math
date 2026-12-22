module
import all TeamC70BlockSum
import all Order144Arithmetic
import all Erdos556External.KopylovEven

/-! Private Erdős #556 handoff under Christian Hissibini. Obtain a long
cycle in the order-139 branch. The main C₇₀ proof still needs the descent
and the exact-length cycle in the dense induced graph. -/
namespace Erdos556External.TeamC70LongCycle

open RamseyC9
set_option autoImplicit false

private theorem small_block {s : Nat} (B : Graph s) (small : s ≤ 69) :
    2 * B.edgeCount ≤ 69 * (s - 1) := by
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
    (avoidLong : ¬ B.HasCycleAtLeast 70) : 2 * B.edgeCount ≤ 69 * (s - 1) := by
  by_cases small : s ≤ 69
  · exact small_block B small
  · have large : 70 ≤ s := by omega
    have cap := KopylovEven.kopylov_even (m := 35) B (by decide) large connected avoidLong
    have first : Nat.choose 36 2 = 630 := by decide
    have second : Nat.choose 68 2 = 2278 := by decide
    rw [first, second, show s - 35 - 1 = s - 36 by omega,
      show s - 2 * 35 + 2 = s - 68 by omega] at cap
    change B.edgeCount ≤ max (630 + 34 * (s - 36)) (2278 + 2 * (s - 68)) at cap
    by_cases ordering : 630 + 34 * (s - 36) ≤ 2278 + 2 * (s - 68)
    · rw [max_eq_right ordering] at cap
      omega
    · rw [max_eq_left (by omega)] at cap
      omega

theorem exists_long_cycle (G : Graph 139) (dense : 4763 ≤ G.edgeCount) :
    G.HasCycleAtLeast 70 :=
  TeamC70BlockSum.long_cycle_at_order139 G dense (fun _ B => connected_block_bound B)

#check exists_long_cycle
#print axioms exists_long_cycle
end Erdos556External.TeamC70LongCycle
