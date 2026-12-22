module
import all TeamC46BlockSum
import all Order144Arithmetic
import all Erdos556External.KopylovEven

/-! Private Erdős #556 handoff under Christian Hissibini. Obtain a long
cycle in the order-91 branch, from the block-wise circumference bound. -/
namespace Erdos556External.TeamC46LongCycle

open RamseyC9
set_option autoImplicit false

private theorem small_block {s : Nat} (B : Graph s) (small : s ≤ 45) :
    2 * B.edgeCount ≤ 45 * (s - 1) := by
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
    (avoidLong : ¬ B.HasCycleAtLeast 46) : 2 * B.edgeCount ≤ 45 * (s - 1) := by
  by_cases small : s ≤ 45
  · exact small_block B small
  · have large : 46 ≤ s := by omega
    have cap := KopylovEven.kopylov_even (m := 23) B (by decide) large connected avoidLong
    have first : Nat.choose 24 2 = 276 := by decide
    have second : Nat.choose 44 2 = 946 := by decide
    rw [first, second, show s - 23 - 1 = s - 24 by omega,
      show s - 2 * 23 + 2 = s - 44 by omega] at cap
    change B.edgeCount ≤ max (276 + 22 * (s - 24)) (946 + 2 * (s - 44)) at cap
    by_cases ordering : 276 + 22 * (s - 24) ≤ 946 + 2 * (s - 44)
    · rw [max_eq_right ordering] at cap
      omega
    · rw [max_eq_left (by omega)] at cap
      omega

theorem exists_long_cycle (G : Graph 91) (dense : 2027 ≤ G.edgeCount) :
    G.HasCycleAtLeast 46 :=
  TeamC46BlockSum.long_cycle_at_order91 G dense (fun _ B => connected_block_bound B)

#check exists_long_cycle
#print axioms exists_long_cycle
end Erdos556External.TeamC46LongCycle
