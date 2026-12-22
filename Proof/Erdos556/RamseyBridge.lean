module
import all Erdos556.Statement

/-! Private #556 formalization under Christian Hissibini.
The numerical comparison uses the least order with the actual colouring
property, not an arbitrary function named Ramsey number. No existence or
upper bound for cycles is assumed globally.
-/
namespace Erdos556

def IsCycleRamseyNumber (n r : Nat) : Prop :=
  RamseyProperty n r ∧ ∀ M < r, ¬ RamseyProperty n M

/-- Restrict a colouring to the first N vertices and lift its exact cycle. -/
theorem ramseyProperty_mono {n N M : Nat} (bound : N ≤ M)
    (property : RamseyProperty n N) : RamseyProperty n M := by
  intro colour symmetric
  let embed : Fin N → Fin M := fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt bound⟩
  have injective : Function.Injective embed := by
    intro i j same
    exact Fin.ext (congrArg (fun x : Fin M => x.val) same)
  obtain ⟨vertices, distinct, c, edges⟩ := property
    (fun x y => colour (embed x) (embed y)) (fun x y => symmetric _ _)
  exact ⟨embed ∘ vertices, injective.comp distinct, c, edges⟩

/-- One proved upper order suffices to obtain a least Ramsey order. -/
theorem leastCycleRamseyOrder {n N : Nat} (property : RamseyProperty n N) :
    ∃ r, IsCycleRamseyNumber n r ∧ r ≤ N := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    classical
    by_cases smaller : ∃ M, M < N ∧ RamseyProperty n M
    · obtain ⟨M, lt, good⟩ := smaller
      obtain ⟨r, least, bound⟩ := ih M lt good
      exact ⟨r, least, Nat.le_trans bound (Nat.le_of_lt lt)⟩
    · exact ⟨N, ⟨property, fun M lt good => smaller ⟨M, lt, good⟩⟩, Nat.le_refl _⟩

theorem ramseyProperty_iff_leastOrderBound {n N : Nat} :
    RamseyProperty n N ↔ ∃ r, IsCycleRamseyNumber n r ∧ r ≤ N := by
  constructor
  · exact leastCycleRamseyOrder
  · rintro ⟨r, least, bound⟩
    exact ramseyProperty_mono bound least.1

/-- This is only an equivalence of goals; neither side is asserted. -/
theorem master_iff_ramseyNumberBound :
    MasterStatement ↔ ∀ n, 4 ≤ n →
      ∃ r, IsCycleRamseyNumber n r ∧ r ≤ 4*n-3 := by
  constructor
  · exact fun master n index => ramseyProperty_iff_leastOrderBound.mp (master n index)
  · exact fun numeric n index => ramseyProperty_iff_leastOrderBound.mpr (numeric n index)

end Erdos556
