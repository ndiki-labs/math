module
import all Erdos556.IndexedPairReservations

/-! Private #556, Christian Hissibini.
Pull reservations on the original cycle back to USED steps of the opened
order, in either orientation. Unused candidate pairs require no reservation.
The old anchors and their recruitment are still explicit input data here.
-/
namespace Erdos556.CycleReservationPullback

open OddWindows SevenPivotOrder TracedOpening IndexedPairReservations

noncomputable def pull {V A : Type u} {g : Nat}
    (W : Fin g → V) (base : Fin g → Option A) (x y : V) : Option A := by
  classical
  exact if h : ∃ i, Pair (W i) (W (next i)) x y then base h.choose else none

theorem pull_some {V A : Type u} {g : Nat} (W : Fin g → V)
    (base : Fin g → Option A) (x y : V) (a : A) (h : pull W base x y=some a) :
    ∃ i, Pair (W i) (W (next i)) x y ∧ base i=some a := by
  classical
  unfold pull at h
  split at h
  · rename_i found
    exact ⟨found.choose, found.choose_spec, h⟩
  · contradiction

theorem pull_none {V A : Type u} {g : Nat} (W : Fin g → V)
    (base : Fin g → Option A) (x y : V)
    (retained : cycleRelation W x y ∨ cycleRelation W y x)
    (h : pull W base x y=none) :
    ∃ i, Pair (W i) (W (next i)) x y ∧ base i=none := by
  classical
  have found : ∃ i, Pair (W i) (W (next i)) x y := by
    rcases retained with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
    · exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨i, Or.inr ⟨rfl, rfl⟩⟩
  unfold pull at h
  rw [dite_eq_left found] at h
  exact ⟨found.choose, found.choose_spec, h⟩

/-- An injective old allocation stays injective on the actually used path
pairs. Reversal is handled by Pair; a simple path cannot use a pair twice.
-/
theorem pulled_distinct {V A : Type u} {g : Nat} {edge : V → V → Prop}
    (W : Fin g → V) (base : Fin g → Option A) (order : Path edge g)
    (oldDistinct : ∀ i j a, base i=some a → base j=some a → i=j) :
    ∀ (i j : Fin (g-1)) (a : A),
      pull W base (order.vertex ⟨i.val, by omega⟩) (order.vertex ⟨i.val+1, by omega⟩)=some a →
      pull W base (order.vertex ⟨j.val, by omega⟩) (order.vertex ⟨j.val+1, by omega⟩)=some a →
      i=j := by
  intro i j a hi hj
  obtain ⟨r, pairR, oldR⟩ := pull_some W base _ _ a hi
  obtain ⟨s, pairS, oldS⟩ := pull_some W base _ _ a hj
  have same : r=s := oldDistinct r s a oldR oldS
  subst s
  apply path_pair_unique order i j
  exact pair_common pairR pairS

end Erdos556.CycleReservationPullback
