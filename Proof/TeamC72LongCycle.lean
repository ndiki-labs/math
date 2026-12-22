module
import all TeamC72BlockSum
import all Order144Arithmetic
import all Erdos556External.KopylovEven

/-! Private Erdős #556 handoff under Christian Hissibini. Obtain a long
cycle in the order-144 branch. The main C₇₂ proof still needs the descent
and the exact-length cycle in the dense induced graph. -/
namespace Erdos556External.TeamC72LongCycle

open RamseyC9
set_option autoImplicit false

private theorem small_block {s : Nat} (B : Graph s) (small : s ≤ 71) :
    2 * B.edgeCount ≤ 71 * (s - 1) := by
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
    (avoidLong : ¬ B.HasCycleAtLeast 72) : 2 * B.edgeCount ≤ 71 * (s - 1) := by
  by_cases small : s ≤ 71
  · exact small_block B small
  · have large : 72 ≤ s := by omega
    have cap := KopylovEven.kopylov_even (m := 36) B (by decide) large connected avoidLong
    have num := Order144Arithmetic.kopylov_linear_branches large
    have first : Nat.choose 37 2 = 666 := by decide
    have second : Nat.choose 70 2 = 2415 := by decide
    rw [first, second, show s - 36 - 1 = s - 37 by omega,
      show s - 2 * 36 + 2 = s - 70 by omega] at cap
    change B.edgeCount ≤ max (666 + 35 * (s - 37)) (2415 + 2 * (s - 70)) at cap
    by_cases ordering : 666 + 35 * (s - 37) ≤ 2415 + 2 * (s - 70)
    · rw [max_eq_right ordering] at cap
      omega
    · rw [max_eq_left (by omega)] at cap
      omega

theorem exists_long_cycle (G : Graph 144) (dense : 5121 ≤ G.edgeCount) :
    G.HasCycleAtLeast 72 :=
  TeamC72BlockSum.long_cycle_at_order144 G dense (fun _ B => connected_block_bound B)

#check exists_long_cycle
#print axioms exists_long_cycle
end Erdos556External.TeamC72LongCycle
