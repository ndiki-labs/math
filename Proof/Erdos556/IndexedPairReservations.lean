module
import all Erdos556.TracedOpening

/-! Private #556, Christian Hissibini.
Reserve an anchor only on a pair USED by a simple path. Unordered path pairs
are unique, so one fresh anchor adds one slot, even when the same unordered
pair also belonged to the old cycle. New reservations take precedence.
-/
namespace Erdos556.IndexedPairReservations

open OddWindows TracedOpening

theorem pair_common {a b x y r s : V}
    (h : Pair a b x y) (h' : Pair a b r s) : Pair x y r s := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h'
  · rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩

noncomputable def fixOnPair {V : Type u} {edge : V → V → Prop} {g : Nat}
    (order : Path edge g) (p q a : V) (base : Fin (g-1) → Option V)
    (i : Fin (g-1)) : Option V := by
  classical
  exact if Pair p q (order.vertex ⟨i.val, by omega⟩)
    (order.vertex ⟨i.val+1, by omega⟩) then some a else base i

theorem fix_range {V : Type u} {edge : V → V → Prop} {g : Nat}
    (order : Path edge g) (p q a : V) (base : Fin (g-1) → Option V)
    (i : Fin (g-1)) (x : V) (h : fixOnPair order p q a base i=some x) :
    x=a ∨ base i=some x := by
  classical
  unfold fixOnPair at h
  split at h
  · exact Or.inl (Option.some.inj h).symm
  · exact Or.inr h

theorem fix_none {V : Type u} {edge : V → V → Prop} {g : Nat}
    (order : Path edge g) (p q a : V) (base : Fin (g-1) → Option V)
    (i : Fin (g-1)) (h : fixOnPair order p q a base i=none) :
    base i=none ∧ ¬ Pair p q (order.vertex ⟨i.val, by omega⟩)
      (order.vertex ⟨i.val+1, by omega⟩) := by
  classical
  unfold fixOnPair at h
  split at h
  · contradiction
  · exact ⟨h, by assumption⟩

theorem fix_distinct {V : Type u} {edge : V → V → Prop} {g : Nat}
    (order : Path edge g) (p q a : V) (base : Fin (g-1) → Option V)
    (distinct : ∀ i j x, base i=some x → base j=some x → i=j)
    (fresh : ∀ i, base i ≠ some a) :
    ∀ i j x, fixOnPair order p q a base i=some x →
      fixOnPair order p q a base j=some x → i=j := by
  classical
  intro i j x hi hj
  unfold fixOnPair at hi hj
  split at hi <;> split at hj
  · apply path_pair_unique order i j
    exact pair_common (by assumption) (by assumption)
  · have equal : a=x := Option.some.inj hi
    exact False.elim (fresh j (by simpa [equal] using hj))
  · have equal : a=x := Option.some.inj hj
    exact False.elim (fresh i (by simpa [equal] using hi))
  · exact distinct i j x hi hj

theorem fix_member {V : Type u} {edge : V → V → Prop} {g : Nat}
    (order : Path edge g) (p q a : V) (base : Fin (g-1) → Option V)
    (choices : Fin (g-1) → List V)
    (old : ∀ i x, base i=some x → x ∈ choices i)
    (new : ∀ i, Pair p q (order.vertex ⟨i.val, by omega⟩)
      (order.vertex ⟨i.val+1, by omega⟩) → a ∈ choices i) :
    ∀ i x, fixOnPair order p q a base i=some x → x ∈ choices i := by
  classical
  intro i x h
  unfold fixOnPair at h
  split at h
  · have equal := Option.some.inj h
    simpa [← equal] using new i (by assumption)
  · exact old i x h

theorem fix_fresh {V : Type u} {edge : V → V → Prop} {g t : Nat}
    (order : Path edge g) (p q a : V) (base : Fin (g-1) → Option V)
    (inside : Fin t → V)
    (old : ∀ i x, base i=some x → ∀ j, inside j ≠ x)
    (new : ∀ j, inside j ≠ a) :
    ∀ i x, fixOnPair order p q a base i=some x → ∀ j, inside j ≠ x := by
  intro i x h
  rcases fix_range order p q a base i x h with rfl | oldH
  · exact new
  · exact old i x oldH

end Erdos556.IndexedPairReservations
