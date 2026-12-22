module
import all C5PositiveShoreIndependence

namespace Erdos556External.C5SixPositiveWitnesses

open RamseyC12 C12ShortCircumference
open scoped BigOperators
set_option autoImplicit false

structure Witnesses {n : Nat} (G : Graph n) (P Z : Finset (Fin n)) (key : Fin n → Nat) where
  vertices : List (Fin n)
  length : vertices.length = 6
  nodup : vertices.Nodup
  inside : ∀ x ∈ vertices, x ∈ P
  ordered : (vertices.map key).Pairwise (· ≤ ·)
  twice : ∀ z ∈ Z, 2 ≤ vertices.countP (G.adj z)

theorem select {n : Nat} (G : Graph n) (P Z : Finset (Fin n)) (key : Fin n → Nat)
    (room : 6 ≤ P.card) (three : Z.card = 3) (each : ∀ z ∈ Z, 2 ≤ G.degreeIn P.toList z) :
    Nonempty (Witnesses G P Z key) := by
  classical
  have source (z : {x // x ∈ Z}) : ∃ T ⊆ P.filter (fun x => G.adj z x = true), T.card = 2 := by
    apply Finset.exists_subset_card_eq
    rw [← C5NeighbourhoodEdges.degree_card]
    exact each z z.property
  choose take hTake nTake using source
  let D := Z.attach.biUnion take
  have dSize : D.card ≤ 6 := by
    have cap := Finset.card_biUnion_le (s := Z.attach) (t := take)
    have sum : (∑ z ∈ Z.attach, (take z).card) = 6 := by simp [nTake, three]
    exact cap.trans_eq sum
  have dInside : D ⊆ P := by
    intro x hx
    obtain ⟨z, _, member⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp (hTake z member)).1
  have slack : 6 - D.card ≤ (P \ D).card := by
    rw [Finset.card_sdiff_of_subset dInside]
    omega
  obtain ⟨U, uInside, uSize⟩ := Finset.exists_subset_card_eq slack
  let S := D ∪ U
  have apart : Disjoint D U := Finset.disjoint_sdiff.mono_right uInside
  have sSize : S.card = 6 := by
    change (D ∪ U).card = 6
    rw [Finset.card_union_of_disjoint apart, uSize]
    omega
  have sInside : S ⊆ P := Finset.union_subset dInside (uInside.trans Finset.sdiff_subset)
  let le (x y : Fin n) : Bool := decide (key x ≤ key y)
  let ordered := S.toList.mergeSort le
  have perm : ordered.Perm S.toList := List.mergeSort_perm S.toList le
  have smooth : ordered.Pairwise (fun a b => le a b = true) :=
    List.pairwise_mergeSort
      (fun a b c ab bc => by simp only [le, decide_eq_true_eq] at ab bc ⊢; omega)
      (fun a b => by simp only [le, Bool.or_eq_true, decide_eq_true_eq]; omega) S.toList
  refine ⟨⟨ordered, perm.length_eq.trans (S.length_toList.trans sSize), perm.nodup_iff.mpr S.nodup_toList,
    (fun x hx => sInside (Finset.mem_toList.mp (perm.mem_iff.mp hx))),
    smooth.map key (fun _ _ h => of_decide_eq_true h), ?_⟩⟩
  intro z hz
  have sub : take ⟨z,hz⟩ ⊆ S.filter (fun x => G.adj z x = true) := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨⟨z,hz⟩, Finset.mem_attach _ _, hx⟩), (Finset.mem_filter.mp (hTake ⟨z,hz⟩ hx)).2⟩
  have cap := Finset.card_le_card sub
  rw [nTake, ← C5NeighbourhoodEdges.degree_card] at cap
  exact (perm.countP_eq (G.adj z)).symm ▸ cap

end Erdos556External.C5SixPositiveWitnesses

#print axioms Erdos556External.C5SixPositiveWitnesses.select
