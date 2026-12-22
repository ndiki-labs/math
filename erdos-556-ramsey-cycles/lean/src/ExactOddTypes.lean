import OddExact556

open Erdos556 Erdos556External.OddEquality
example : ∀ n : Nat, 5 ≤ n → n % 2 = 1 →
    RamseyProperty n (4 * n - 3) ∧
      ∀ r < 4 * n - 3, ¬ RamseyProperty n r := odd_exact
example : IsCycleRamseyNumber 5 17 := odd_exact 5 (by decide) (by decide)
example : IsCycleRamseyNumber 7 25 := odd_exact 7 (by decide) (by decide)
example : IsCycleRamseyNumber 9 33 := odd_exact 9 (by decide) (by decide)
example : IsCycleRamseyNumber 11 41 := odd_exact 11 (by decide) (by decide)
example : IsCycleRamseyNumber 13 49 := odd_exact 13 (by decide) (by decide)
example : IsCycleRamseyNumber 31 121 := odd_exact 31 (by decide) (by decide)
example : IsCycleRamseyNumber 33 129 := odd_exact 33 (by decide) (by decide)
example : IsCycleRamseyNumber 583 2329 := odd_exact 583 (by decide) (by decide)
example : ¬ ((4 : Nat) ≥ 5) := by decide
example : ¬ ((6 : Nat) % 2 = 1) := by decide
#print axioms Erdos556External.OddEquality.odd_exact
