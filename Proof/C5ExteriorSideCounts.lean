module
import all C5ExteriorSingles
import all C5ZeroAttachmentReserve

namespace Erdos556External.C5ExteriorSideCounts

open RamseyC12 C12ShortCircumference C5NeighbourhoodReserve
open C5NeighbourhoodExterior C5NeighbourhoodBudget
open C5ArrangeMatching
open scoped BigOperators
set_option autoImplicit false

theorem cut_sum {n : Nat} (G : Graph n) (S T : Finset (Fin n)) :
    G.cutCount S.toList T.toList = ∑ x ∈ S, G.degreeIn T.toList x := by
  unfold RamseyC12.Graph.cutCount
  exact (by simpa only [Finset.toList_toFinset] using List.sum_toFinset (G.degreeIn T.toList) S.nodup_toList :
    (∑ x ∈ S, G.degreeIn T.toList x) = (S.toList.map (G.degreeIn T.toList)).sum).symm

theorem large_subset {n : Nat} (G : Graph n) (v : Fin n) :
    largeRows G v ⊆ exterior G v \ zeroRows G v := by
  intro x hx
  obtain ⟨outer, many⟩ := Finset.mem_filter.mp hx
  obtain ⟨unequal, far⟩ := Finset.mem_sdiff.mp outer
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
  · intro hx'
    rcases Finset.mem_insert.mp hx' with eq | near
    · exact (Finset.mem_erase.mp unequal).1 eq
    · exact far near
  · intro zero
    have no := (Finset.mem_filter.mp zero).2
    omega

theorem zero_subset {n : Nat} (G : Graph n) (v : Fin n) :
    zeroRows G v ⊆ exterior G v := fun _ hx =>
  (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1

theorem zero_isolate_cap (G : Graph 17) (v : Fin 17) (avoid : ¬ G.ContainsCycle 5)
    (noMatching : ∀ U : Finset (Fin 17), U.card = 9 → ¬ UniqueNeighbour (relation G) U)
    (degree : G.degree v = 7) (enough : 2 ≤ (zeroRows G v).card) :
    (isolates G v).card ≤ 4 := by
  let Z := zeroRows G v
  have apart : Disjoint (near G v) Z := Finset.disjoint_left.mpr (fun x hx hz =>
    (Finset.mem_sdiff.mp (zero_subset G v hz)).2 (Finset.mem_insert_of_mem hx))
  have noCross (x : Fin 17) (hx : x ∈ near G v) (y : Fin 17) (hy : y ∈ Z) :
      ¬ (relation G).Adj x y := by
    intro adj
    have empty := Finset.card_eq_zero.mp (Finset.mem_filter.mp hy).2
    have member : x ∈ row G v y := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2, (relation G).symmetric adj⟩
    simp [empty] at member
  have reserve := C5ZeroAttachmentReserve.budget G v avoid noMatching Z apart noCross
  rw [degree, Nat.min_eq_right enough] at reserve
  omega

theorem edges_positive {n : Nat} (G : Graph n) (v : Fin n) (avoid : ¬ G.ContainsCycle 5) :
    G.edgeCountIn (exterior G v \ zeroRows G v).toList = G.edgeCountIn (singleRows G v).toList := by
  classical
  let E := exterior G v
  let Z := zeroRows G v
  let M := multiple G v
  let L := singleRows G v
  let P := E \ Z
  have mInside : M ⊆ P := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hx).1,
      fun hz => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).2 hx⟩
  have cover : M ∪ L = P := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hm | hl
      · exact mInside hm
      · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hl).1).1,
          (Finset.mem_sdiff.mp hl).2⟩
    · intro hx
      by_cases hm : x ∈ M
      · exact Finset.mem_union_left _ hm
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, hm⟩,
            (Finset.mem_sdiff.mp hx).2⟩)
  have apart : Disjoint M L := Finset.disjoint_left.mpr (fun _ hm hl =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hl).1).2 hm)
  have empty : G.edgeCountIn M.toList = 0 := by
    apply C5NeighbourhoodEdges.no_edges
    intro x hx y hy
    obtain ⟨outer, many⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hy)
    exact Bool.eq_false_of_not_eq_true
      (C5ExteriorSingles.nonlink_of_multiple G v avoid (Finset.mem_toList.mp hx) outer
        (Finset.card_pos.mp (by omega)))
  have cross : G.cutCount M.toList L.toList = 0 := by
    apply G.cutCount_zero
    intro x hx y hy
    have hl := Finset.mem_toList.mp hy
    exact Bool.eq_false_of_not_eq_true
      (C5ExteriorSingles.nonlink_of_multiple G v avoid (Finset.mem_toList.mp hx)
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hl).1).1
        (Finset.card_pos.mp (by rw [C5ExteriorSingles.single_size G v y hl]; decide)))
  have split := C5NeighbourhoodEdges.edge_split G M L apart
  rw [cover, empty, cross, Nat.zero_add, Nat.add_zero] at split
  exact split

theorem real_cut {n : Nat} (G : Graph n) (v : Fin n) (avoid : ¬ G.ContainsCycle 5) :
    let E := exterior G v
    let Z := zeroRows G v
    let T := largeRows G v
    let L := singleRows G v
    G.edgeCountIn E.toList ≤ G.edgeCountIn Z.toList + G.edgeCountIn L.toList +
      (∑ x ∈ Z, G.degreeIn T.toList x) + Z.card * (E.card - Z.card - T.card) := by
  classical
  intro E Z T L
  let P := E \ Z
  let R := P \ T
  have zInE : Z ⊆ E := zero_subset G v
  have tInP : T ⊆ P := large_subset G v
  have join : T ∪ R = P := Finset.union_sdiff_of_subset tInP
  have apart : Disjoint T R := Finset.disjoint_sdiff
  have split := C5NeighbourhoodEdges.edge_split G Z P (Finset.disjoint_sdiff (s := Z) (t := E))
  rw [Finset.union_sdiff_of_subset zInE, edges_positive G v avoid, cut_sum] at split
  have row (x : Fin n) : G.degreeIn P.toList x ≤ G.degreeIn T.toList x + R.card := by
    rw [C5NeighbourhoodEdges.degree_card, C5NeighbourhoodEdges.degree_card, ← join,
      Finset.filter_union, Finset.card_union_of_disjoint (apart.mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    exact Nat.add_le_add_left (Finset.card_le_card (Finset.filter_subset _ _)) _
  have sum := Finset.sum_le_sum (s := Z) (fun x _ => row x)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset tInP,
    Finset.card_sdiff_of_subset zInE] at sum
  change (∑ x ∈ Z, G.degreeIn P.toList x) ≤
    (∑ x ∈ Z, G.degreeIn T.toList x) + Z.card * (E.card - Z.card - T.card) at sum
  change G.edgeCountIn E.toList = G.edgeCountIn Z.toList + G.edgeCountIn L.toList +
    (∑ x ∈ Z, G.degreeIn P.toList x) at split
  omega

end Erdos556External.C5ExteriorSideCounts

#print axioms Erdos556External.C5ExteriorSideCounts.real_cut
