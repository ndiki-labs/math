module
import all C5ExteriorSingles
import all C5ZeroAttachmentReserve

/-! A second use of the nine-vertex matching obstruction for the C5 reduction.
    Select disjoint edges and isolated vertices outside the centre by keeping
    all multiple rows and at least two thirds of the single rows. -/
namespace Erdos556External.C5ExteriorDissociation

open RamseyC12 C12ShortCircumference C5NeighbourhoodExterior
open C5NeighbourhoodReserve C5NeighbourhoodBudget C5NeighbourhoodDissociation
open C5ArrangeMatching

set_option autoImplicit false

theorem single_rows_no_three {n : Nat} (G : Graph n) (v : Fin n)
    (avoid : ¬ G.ContainsCycle 5) :
    NoThree (relation G) (singleRows G v) := by
  classical
  let L := singleRows G v
  have exteriorOf (x : Fin n) (hx : x ∈ L) : x ∈ exterior G v :=
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1
  have anchor (x : Fin n) (hx : x ∈ L) : ∃ a, a ∈ row G v x :=
    Finset.card_pos.mp (by rw [C5ExteriorSingles.single_size G v x hx]; decide)
  intro a ha b hb c hc d hd ac ad bd ab bc cd
  obtain ⟨i, ai⟩ := anchor a ha
  obtain ⟨j, bj⟩ := anchor b hb
  obtain ⟨k, ck⟩ := anchor c hc
  obtain ⟨l, dl⟩ := anchor d hd
  have ij := C5ExteriorSingles.same_anchor G v avoid (exteriorOf a ha) (exteriorOf b hb) ai bj ab
  have jk := C5ExteriorSingles.same_anchor G v avoid (exteriorOf b hb) (exteriorOf c hc) bj ck bc
  have kl := C5ExteriorSingles.same_anchor G v avoid (exteriorOf c hc) (exteriorOf d hd) ck dl cd
  let S := ({a,b,c,d} : Finset (Fin n))
  have linked (x : Fin n) (hx : x ∈ S) : (relation G).Adj i x := by
    have atI (y : Fin n) (hy : i ∈ row G v y) : (relation G).Adj i y :=
      (relation G).symmetric (Finset.mem_filter.mp hy).2.2
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact atI _ ai
    · exact atI _ (ij.symm ▸ bj)
    · exact atI _ ((ij.trans jk).symm ▸ ck)
    · exact atI _ ((ij.trans (jk.trans kl)).symm ▸ dl)
  exact C5NeighbourhoodDegree.no_three G i S linked avoid
    a (by simp [S]) b (by simp [S]) c (by simp [S]) d (by simp [S]) ac ad bd ab bc cd

theorem exterior_matching_budget {n : Nat} (G : Graph n) (v : Fin n)
    (avoid : ¬ G.ContainsCycle 5)
    (noMatching : ∀ S : Finset (Fin n), S.card = 9 → ¬ UniqueNeighbour (relation G) S) :
    3 * (multiple G v).card + 2 * (singleRows G v).card ≤ 21 := by
  classical
  let H := relation G
  let M := multiple G v
  let L := singleRows G v
  let V : Finset (Fin n) := {v}
  obtain ⟨U, uL, goodU, uSize⟩ := select H L (single_rows_no_three G v avoid)
  have outM : M ⊆ exterior G v := Finset.filter_subset _ _
  have outU (x : Fin n) (hx : x ∈ U) : x ∈ exterior G v :=
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (uL hx)).1).1
  have split : Disjoint M U := Finset.disjoint_left.mpr (fun _ hx hy =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (uL hy)).1).2 hx)
  have positiveM (x : Fin n) (hx : x ∈ M) : (row G v x).Nonempty :=
    Finset.card_pos.mp (by have bound := (Finset.mem_filter.mp hx).2; omega)
  have positiveU (x : Fin n) (hx : x ∈ U) : (row G v x).Nonempty :=
    Finset.card_pos.mp (by rw [C5ExteriorSingles.single_size G v x (uL hx)]; decide)
  have goodM : UniqueNeighbour H M := by
    intro a ha b hb c hc ab ac
    exact (C5ExteriorSingles.nonlink_of_multiple G v avoid ha (outM hb) (positiveM b hb) ab).elim
  have goodMU := C5ZeroAttachmentReserve.union_matching H M U goodM goodU
    (fun a ha b hb => C5ExteriorSingles.nonlink_of_multiple G v avoid ha (outU b hb) (positiveU b hb))
  have outMU (x : Fin n) (hx : x ∈ M ∪ U) : x ∈ exterior G v :=
    (Finset.mem_union.mp hx).elim (fun h => outM h) (outU x)
  have apart : Disjoint V (M ∪ U) := by
    apply Finset.disjoint_left.mpr
    intro x hx hm
    have equal : x = v := Finset.mem_singleton.mp hx
    exact (Finset.mem_sdiff.mp (outMU x hm)).2 (equal ▸ Finset.mem_insert_self _ _)
  have capV : V.card = 1 := by simp [V]
  have goodV : UniqueNeighbour H V := C5ZeroAttachmentReserve.two_vertices H V (by omega)
  have good := C5ZeroAttachmentReserve.union_matching H V (M ∪ U) goodV goodMU (by
    intro a ha b hb edge
    have equal : a = v := Finset.mem_singleton.mp ha
    exact (Finset.mem_sdiff.mp (outMU b hb)).2
      (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, equal ▸ edge⟩)))
  have small : (V ∪ (M ∪ U)).card ≤ 8 := by
    by_contra! large
    obtain ⟨T, inside, exactly⟩ := Finset.exists_subset_card_eq (by omega : 9 ≤ (V ∪ (M ∪ U)).card)
    exact noMatching T exactly (fun a ha b hb c hc =>
      good a (inside ha) b (inside hb) c (inside hc))
  rw [Finset.card_union_of_disjoint apart, capV, Finset.card_union_of_disjoint split] at small
  change 2 * L.card ≤ 3 * U.card at uSize
  change 3 * M.card + 2 * L.card ≤ 21
  omega

#print axioms single_rows_no_three
#print axioms exterior_matching_budget
end Erdos556External.C5ExteriorDissociation
