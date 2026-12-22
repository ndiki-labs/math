module
import Std

/-! Private, Christian Hissibini. Source r85 / audit r78, odd coupled return:
two replacement lists with at least two choices and one with at least three.
This consumes lists ALREADY outside R0 and the free internal path. It proves
neither their recruitment nor the rotation/permutation of the witness order.
-/
namespace Erdos556.ThreeTransitions

variable {V : Type u}

theorem chooseFresh (candidates banned : List V) (distinct : candidates.Nodup)
    (room : banned.length < candidates.length) :
    ∃ x, x ∈ candidates ∧ x ∉ banned := by
  apply Classical.byContradiction
  intro none
  have subset : candidates ⊆ banned := by
    intro x hx
    apply Classical.byContradiction
    intro absent
    exact none ⟨x, hx, absent⟩
  have bound := distinct.length_le_of_subset subset
  omega

/-- Three actual two-edge transitions with fresh, pairwise distinct anchors.
List order is the source's allocation order: capacities 2, 2, then 3.
The reserved predicate can include the entire old reserve and internal path.
No assumption about unused edges or other witness pairs is inferred. -/
theorem threeTransitionAnchors
    (edge : V → V → Prop) (reserved : V → Prop)
    (a0 a1 b0 b1 c0 c1 : V) (A B C : List V)
    (distinctA : A.Nodup) (distinctB : B.Nodup) (distinctC : C.Nodup)
    (sizeA : 2 ≤ A.length) (sizeB : 2 ≤ B.length) (sizeC : 3 ≤ C.length)
    (choicesA : ∀ x ∈ A, edge a0 x ∧ edge x a1 ∧ ¬ reserved x)
    (choicesB : ∀ x ∈ B, edge b0 x ∧ edge x b1 ∧ ¬ reserved x)
    (choicesC : ∀ x ∈ C, edge c0 x ∧ edge x c1 ∧ ¬ reserved x) :
    ∃ a b c : V,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (edge a0 a ∧ edge a a1 ∧ ¬ reserved a) ∧
      (edge b0 b ∧ edge b b1 ∧ ¬ reserved b) ∧
      (edge c0 c ∧ edge c c1 ∧ ¬ reserved c) := by
  obtain ⟨a, ha, _⟩ := chooseFresh A [] distinctA (by simp; omega)
  obtain ⟨b, hb, notA⟩ := chooseFresh B [a] distinctB (by simp; omega)
  obtain ⟨c, hc, notAB⟩ := chooseFresh C [a,b] distinctC (by simp; omega)
  have ba : b ≠ a := by simpa using notA
  have ca : c ≠ a := by intro h; apply notAB; simp [h]
  have cb : c ≠ b := by intro h; apply notAB; simp [h]
  exact ⟨a, b, c, Ne.symm ba, Ne.symm ca, Ne.symm cb,
    choicesA a ha, choicesB b hb, choicesC c hc⟩

end Erdos556.ThreeTransitions
