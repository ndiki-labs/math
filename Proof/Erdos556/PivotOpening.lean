module
import all Splices

/-! Private work directed by Christian Hissibini.
Source r85: IMPAIRS-BLOC2-SEUIL-798.md and audit r78, opening the witness
order at prescribed ends; the parent review describes the cut into two paths.
Here `edge` may be the symmetric relation of usable witness transitions.
The decomposition into the two cut paths and the replacement transitions are
explicit premises, not recruited by this consumer.
-/
namespace Erdos556.PivotOpening

open Erdos556Splices

theorem reverseChain {V : Type u} {edge : V → V → Prop}
    (symmetric : ∀ {x y}, edge x y → edge y x)
    {vertices : List V} (chain : Chain edge vertices) :
    Chain edge vertices.reverse := by
  induction chain with
  | nil => exact .nil
  | single x => exact .single x
  | @cons x y tail xy _ ih =>
    have last : (y :: tail).reverse.getLast? = some y := by simp
    have joined := joinChain ih (.single x) last rfl (symmetric xy)
    simpa only [List.reverse_cons] using joined

/-- Of the three interior positions 2,4,6 in a seven-pivot block,
two forbidden consecutive pairs cannot cover every candidate. -/
theorem threePivotCandidates (a b : Nat) :
    ∃ z : Nat, (z = 2 ∨ z = 4 ∨ z = 6) ∧ 1 < z ∧ z < 7 ∧
      z ≠ a ∧ z ≠ a+1 ∧ z ≠ b ∧ z ≠ b+1 := by
  by_cases h2 : 2 ≠ a ∧ 2 ≠ a+1 ∧ 2 ≠ b ∧ 2 ≠ b+1
  · exact ⟨2, by omega⟩
  by_cases h4 : 4 ≠ a ∧ 4 ≠ a+1 ∧ 4 ≠ b ∧ 4 ≠ b+1
  · exact ⟨4, by omega⟩
  exact ⟨6, by omega⟩

/-- Cut paths are u...p,z,q...b and v...a. Move the interior pivot z:
join p--q, b--z, z--a and reverse the second path. The result starts at u,
ends at v, contains exactly the same witnesses, and is simple.

The three new transition edges are the only extra edge premises; all retained
steps come from the three supplied path pieces (one reversed). Simplicity is
proved by a permutation, not by an unstated disjointness assumption.
-/
theorem openAtInteriorPivot {V : Type u} {edge : V → V → Prop}
    (symmetric : ∀ {x y}, edge x y → edge y x)
    (pre post other : List V) (u v p q b a z : V)
    (originalDistinct : (pre ++ [z] ++ post ++ other).Nodup)
    (preOk : Simple edge pre) (postOk : Simple edge post) (otherOk : Simple edge other)
    (start : pre.head? = some u) (preEnd : pre.getLast? = some p)
    (postStart : post.head? = some q) (postEnd : post.getLast? = some b)
    (otherStart : other.head? = some v) (otherEnd : other.getLast? = some a)
    (replaceOld : edge p q) (intoPivot : edge b z) (fromPivot : edge z a) :
    let opened := pre ++ post ++ [z] ++ other.reverse
    Simple edge opened ∧ opened.head? = some u ∧ opened.getLast? = some v ∧
      opened.Perm (pre ++ [z] ++ post ++ other) ∧
      opened.length = (pre ++ [z] ++ post ++ other).length := by
  have perm : (pre ++ post ++ [z] ++ other.reverse).Perm
      (pre ++ [z] ++ post ++ other) := by
    have swapped := (List.perm_append_comm (l₁ := post) (l₂ := [z])).append_left pre
    have whole := swapped.append (List.reverse_perm other)
    simpa only [List.append_assoc] using whole
  have first := joinChain preOk.2 postOk.2 preEnd postStart replaceOld
  have firstEnd : (pre ++ post).getLast? = some b := by
    simp [List.getLast?_append, postEnd]
  have second := joinChain first (.single z) firstEnd rfl intoPivot
  have secondEnd : (pre ++ post ++ [z]).getLast? = some z := by simp
  have reversedStart : other.reverse.head? = some a := by simpa using otherEnd
  have chain := joinChain second (reverseChain symmetric otherOk.2)
    secondEnd reversedStart fromPivot
  refine ⟨⟨perm.symm.nodup originalDistinct, chain⟩, ?_, ?_, perm, perm.length_eq⟩
  · simp [List.head?_append, start]
  · have reversedEnd : other.reverse.getLast? = some v := by simpa using otherStart
    rw [List.getLast?_append, reversedEnd]
    rfl

end Erdos556.PivotOpening
