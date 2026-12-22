module
import all TeamC48BlockSum
import all Order144Arithmetic
import all Erdos556External.KopylovEven

/-! Private Erdős #556 handoff under Christian Hissibini. Obtain a long
cycle in the order-95 branch, from the block-wise circumference bound. -/
namespace Erdos556External.TeamC48LongCycle

open RamseyC9
set_option autoImplicit false

private theorem small_block {s : Nat} (B : Graph s) (small : s ≤ 47) :
    2 * B.edgeCount ≤ 47 * (s - 1) := by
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
    (avoidLong : ¬ B.HasCycleAtLeast 48) : 2 * B.edgeCount ≤ 47 * (s - 1) := by
  by_cases small : s ≤ 47
  · exact small_block B small
  · have large : 48 ≤ s := by omega
    have cap := KopylovEven.kopylov_even (m := 24) B (by decide) large connected avoidLong
    have first : Nat.choose 25 2 = 300 := by decide
    have second : Nat.choose 46 2 = 1035 := by decide
    rw [first, second, show s - 24 - 1 = s - 25 by omega,
      show s - 2 * 24 + 2 = s - 46 by omega] at cap
    change B.edgeCount ≤ max (300 + 23 * (s - 25)) (1035 + 2 * (s - 46)) at cap
    by_cases ordering : 300 + 23 * (s - 25) ≤ 1035 + 2 * (s - 46)
    · rw [max_eq_right ordering] at cap
      omega
    · rw [max_eq_left (by omega)] at cap
      omega

theorem exists_long_cycle (G : Graph 95) (dense : 2211 ≤ G.edgeCount) :
    G.HasCycleAtLeast 48 :=
  TeamC48BlockSum.long_cycle_at_order95 G dense (fun _ B => connected_block_bound B)

#check exists_long_cycle
#print axioms exists_long_cycle
end Erdos556External.TeamC48LongCycle
