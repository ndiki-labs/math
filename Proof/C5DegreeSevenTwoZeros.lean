module
import all C5SmallInducedCap
import all C5ExteriorSingles
import all C5ZeroAttachmentReserve

namespace Erdos556External.C5DegreeSevenTwoZeros

open RamseyC12 C12ShortCircumference C5ArrangeMatching
open C5NeighbourhoodReserve C5NeighbourhoodExterior C5NeighbourhoodBudget
open scoped BigOperators
set_option autoImplicit false

private theorem cut_sum {n : Nat} (G : Graph n) (S T : Finset (Fin n)) :
    G.cutCount S.toList T.toList = ∑ x ∈ S, G.degreeIn T.toList x := by
  unfold RamseyC12.Graph.cutCount
  exact (by simpa only [Finset.toList_toFinset] using List.sum_toFinset (G.degreeIn T.toList) S.nodup_toList :
    (∑ x ∈ S, G.degreeIn T.toList x) = (S.toList.map (G.degreeIn T.toList)).sum).symm

private theorem exterior_lower_cap {n : Nat} (G : Graph n) (v : Fin n)
    (avoid : ¬ G.ContainsCycle 5) :
    G.edgeCountIn (exterior G v).toList ≤ (multiple G v).card * (zeroRows G v).card +
      G.edgeCountIn (lowerRows G v).toList := by
  classical
  let M := multiple G v
  let R := lowerRows G v
  let Z := zeroRows G v
  let E := exterior G v
  have mInside : M ⊆ E := Finset.filter_subset _ _
  have noEdges : G.edgeCountIn M.toList = 0 := by
    apply C5NeighbourhoodEdges.no_edges
    intro x hx y hy
    obtain ⟨outer, many⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hy)
    exact Bool.eq_false_of_not_eq_true
      (C5ExteriorSingles.nonlink_of_multiple G v avoid (Finset.mem_toList.mp hx) outer
        (Finset.card_pos.mp (by omega)))
  have cross : G.cutCount M.toList R.toList ≤ M.card * Z.card := by
    rw [cut_sum]
    simp_rw [C5NeighbourhoodEdges.degree_card]
    have each (x : Fin n) (hx : x ∈ M) : (R.filter (fun y => G.adj x y = true)).card ≤ Z.card := by
      apply Finset.card_le_card
      intro y hy
      obtain ⟨low, adj⟩ := Finset.mem_filter.mp hy
      refine Finset.mem_filter.mpr ⟨low, Nat.eq_zero_of_not_pos (fun positive => ?_)⟩
      exact C5ExteriorSingles.nonlink_of_multiple G v avoid hx (Finset.mem_sdiff.mp low).1
        (Finset.card_pos.mp positive) adj
    simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum (s := M) each
  have split := C5NeighbourhoodEdges.edge_split G M R (Finset.disjoint_sdiff (s := M) (t := E))
  rw [Finset.union_sdiff_of_subset mInside, noEdges, Nat.zero_add] at split
  change G.edgeCountIn E.toList ≤ M.card * Z.card + G.edgeCountIn R.toList
  rw [split]
  omega

private theorem profile (i t q l a e : Nat)
    (iCap : i ≤ 4) (space : l + q + t = 7) (big : t = 0 ∨ 3 ≤ i)
    (tri : 2 * (7 - i) + 3 * t ≤ 24)
    (dense : 46 ≤ 7 + a + e + l + 2*q + i*t)
    (aCap : a ≤ 7-i) (eCap : e ≤ 15+l) : i = 4 ∧ 4 ≤ t := by
  have options : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl <;> omega

private theorem two_or_fewer_singles (G : Graph 17) (v : Fin 17)
    (avoid : ¬ G.ContainsCycle 5)
    (noMatching : ∀ U : Finset (Fin 17), U.card = 9 → ¬ UniqueNeighbour (relation G) U)
    (outSize : (exterior G v).card = 9) (zSize : (zeroRows G v).card = 2)
    (aSize : (active G v).card = 3) (lSize : (singleRows G v).card ≤ 2) : False := by
  classical
  let H := relation G
  let A := active G v
  let E := exterior G v
  let Z := zeroRows G v
  let L := singleRows G v
  let M := multiple G v
  let P := E \ Z
  let Anchors := L.biUnion (row G v)
  have anchorCap : Anchors.card ≤ L.card := by
    have card := Finset.card_biUnion_le (s := L) (t := row G v)
    have sum : (∑ x ∈ L, (row G v x).card) = L.card := by
      calc
        _ = ∑ _x ∈ L, (1 : Nat) :=
          Finset.sum_congr rfl (fun x hx => C5ExteriorSingles.single_size G v x hx)
        _ = _ := by simp
    exact card.trans (Nat.le_of_eq sum)
  obtain ⟨a, aActive, noAnchor⟩ : ∃ a ∈ A, a ∉ Anchors := by
    by_contra! contained
    have card := Finset.card_le_card contained
    change A.card = 3 at aSize
    change L.card ≤ 2 at lSize
    omega
  have zOuter : Z ⊆ E := fun _ hx => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1
  have pSize : P.card = 7 := by
    change (E \ Z).card = 7
    rw [Finset.card_sdiff_of_subset zOuter, outSize, zSize]
  have nonzero (x : Fin 17) (hx : x ∈ P) : (row G v x).Nonempty := by
    by_contra missing
    have rowZero := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp missing)
    have xE := (Finset.mem_sdiff.mp hx).1
    have xM : x ∉ M := fun hm => by
      have h := (Finset.mem_filter.mp hm).2
      omega
    exact (Finset.mem_sdiff.mp hx).2
      (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨xE, xM⟩, rowZero⟩)
  have asSingle (x : Fin 17) (hx : x ∈ P) (outside : x ∉ M) : x ∈ L :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, outside⟩,
      (Finset.mem_sdiff.mp hx).2⟩
  have pGood : UniqueNeighbour H P := by
    intro x hx y hy z hz xy xz
    have noMulti (b c : Fin 17) (hc : c ∈ P) (edge : H.Adj b c) : b ∉ M :=
      fun hb => C5ExteriorSingles.nonlink_of_multiple G v avoid hb
        (Finset.mem_sdiff.mp hc).1 (nonzero c hc) edge
    have unique := C5ZeroAttachmentReserve.two_vertices H L lSize
    exact unique x (asSingle x hx (noMulti x y hy xy))
      y (asSingle y hy (noMulti y x hx (H.symmetric xy)))
      z (asSingle z hz (noMulti z x hx (H.symmetric xz))) xy xz
  have aNear : a ∈ near G v := (Finset.mem_sdiff.mp aActive).1
  have vOutside (x : Fin 17) (hx : x ∈ P) : ¬ H.Adj v x := by
    intro link
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2
      (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, link⟩))
  have aOutside (x : Fin 17) (hx : x ∈ P) : ¬ H.Adj a x := by
    intro link
    by_cases multi : x ∈ M
    · exact C5ExteriorSingles.multi_avoids_active_three G v avoid aSize multi aActive link
    · apply noAnchor
      exact Finset.mem_biUnion.mpr ⟨x, asSingle x hx multi, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp aNear).2, H.symmetric link⟩⟩
  have two : ({v, a} : Finset (Fin 17)).card = 2 :=
    Finset.card_pair (fun eq => H.loopless v (eq.symm ▸ (Finset.mem_filter.mp aNear).2))
  have separated : Disjoint ({v, a} : Finset (Fin 17)) P := by
    apply Finset.disjoint_left.mpr
    intro x hx hp
    have forbidden := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).2
    apply forbidden
    rcases Finset.mem_insert.mp hx with eq | ha
    · exact eq.symm ▸ Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem ((Finset.mem_singleton.mp ha).symm ▸ aNear)
  have joined := C5ZeroAttachmentReserve.union_matching H {v, a} P
    (C5ZeroAttachmentReserve.two_vertices H {v, a} two.le) pGood (fun x hx y hy => by
      rcases Finset.mem_insert.mp hx with eq | fromA
      · exact eq.symm ▸ vOutside y hy
      · exact (Finset.mem_singleton.mp fromA).symm ▸ aOutside y hy)
  exact noMatching _ (by rw [Finset.card_union_of_disjoint separated, two, pSize]) joined

theorem excluded (G : Graph 17) (v : Fin 17) (avoid : ¬ G.ContainsCycle 5)
    (dense : 46 ≤ G.edgeCount)
    (noMatching : ∀ U : Finset (Fin 17), U.card = 9 → ¬ UniqueNeighbour (relation G) U)
    (degree : G.degree v = 7) (zSize : (zeroRows G v).card = 2) : False := by
  classical
  let E := exterior G v
  let A := active G v
  let I := isolates G v
  let Z := zeroRows G v
  let M := multiple G v
  let R := lowerRows G v
  let Q := twice G v
  let T := largeRows G v
  let L := singleRows G v
  obtain ⟨fits, _, total, aCap, _, aSize, eSize, lSize⟩ := measured G v avoid noMatching
  change C5HighDegreeBudget.fits (G.degree v) Z.card I.card Q.card T.card at fits
  change G.edgeCount ≤ G.degree v + G.edgeCountIn A.toList + G.edgeCountIn E.toList +
    L.card + 2 * Q.card + I.card * T.card at total
  change G.edgeCountIn A.toList ≤ G.degree v - I.card at aCap
  change A.card = G.degree v - I.card at aSize
  change E.card = 16 - G.degree v at eSize
  change L.card = 16 - G.degree v - Z.card - Q.card - T.card at lSize
  change Z.card = 2 at zSize
  rw [degree] at fits total aCap aSize eSize lSize
  rw [zSize] at fits lSize
  have zOuter : Z ⊆ E := fun _ hx => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1
  have disjoint : Disjoint (near G v) Z := Finset.disjoint_left.mpr (fun x hx hz =>
    (Finset.mem_sdiff.mp (zOuter hz)).2 (Finset.mem_insert_of_mem hx))
  have noCross (x : Fin 17) (hx : x ∈ near G v) (y : Fin 17) (hy : y ∈ Z) :
      ¬ (relation G).Adj x y := by
    intro adj
    have empty := Finset.card_eq_zero.mp (Finset.mem_filter.mp hy).2
    have member : x ∈ row G v y := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2, (relation G).symmetric adj⟩
    simp [empty] at member
  have reserve := C5ZeroAttachmentReserve.budget G v avoid noMatching Z disjoint noCross
  change 2 * G.degree v + I.card + 3 * min Z.card 2 ≤ 24 at reserve
  rw [degree, zSize] at reserve
  have eCap := C5ExteriorSingles.exterior_cap G v avoid
  change G.edgeCountIn E.toList ≤ (E.card - Z.card)*Z.card + L.card + Z.card*(Z.card-1)/2 at eCap
  rw [eSize, zSize] at eCap
  have qAndT := fits.2.1
  have ledger := profile I.card T.card Q.card L.card (G.edgeCountIn A.toList)
    (G.edgeCountIn E.toList) (by omega) (by omega) fits.2.2.2.2 fits.2.2.2.1 (dense.trans total) aCap (by omega)
  have aThree : A.card = 3 := by rw [aSize, ledger.1]
  by_cases few : L.card ≤ 2
  · exact two_or_fewer_singles G v avoid noMatching eSize zSize aThree few
  have qZero : Q.card = 0 := by omega
  have tFour : T.card = 4 := by omega
  have lThree : L.card = 3 := by omega
  have zInR : Z ⊆ R := Finset.filter_subset _ _
  have rFive : R.card = 5 := by
    change (R \ Z).card = 3 at lThree
    rw [Finset.card_sdiff_of_subset zInR] at lThree
    omega
  have mInE : M ⊆ E := Finset.filter_subset _ _
  have mFour : M.card = 4 := by
    change (E \ M).card = 5 at rFive
    rw [Finset.card_sdiff_of_subset mInE] at rFive
    omega
  have lower := C5SmallInducedCap.five G avoid R rFive
  have upper := exterior_lower_cap G v avoid
  change G.edgeCountIn E.toList ≤ M.card * Z.card + G.edgeCountIn R.toList at upper
  rw [mFour, zSize] at upper
  rw [ledger.1, qZero, tFour, lThree] at total
  rw [ledger.1] at aCap
  omega

end Erdos556External.C5DegreeSevenTwoZeros

#print axioms Erdos556External.C5DegreeSevenTwoZeros.excluded
