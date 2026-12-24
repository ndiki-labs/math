module
import all C5DegreeSevenFourZeros
import all C5DegreeSevenPathReserve
import all C5ThreeZeroProfiles

namespace Erdos556External.C5DegreeSevenThreeZeros

open RamseyC12 C12ShortCircumference C5ArrangeMatching
open C5NeighbourhoodReserve C5NeighbourhoodBudget C5ExteriorSideCounts C5ThreeZeroProfiles
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

theorem excluded (G : Graph 17) (v : Fin 17) (avoid : ¬ G.ContainsCycle 5)
    (dense : 46 ≤ G.edgeCount)
    (noMatching : ∀ U : Finset (Fin 17), U.card = 9 → ¬ UniqueNeighbour (relation G) U)
    (degree : G.degree v = 7) (zSize : (zeroRows G v).card = 3) : False := by
  classical
  let H := relation G
  let E := exterior G v
  let A := active G v
  let I := isolates G v
  let Z := zeroRows G v
  let Q := twice G v
  let T := largeRows G v
  let L := singleRows G v
  obtain ⟨fits, _, total, aCap, _, aSize, eSize, lSize⟩ := measured G v avoid noMatching
  change C5HighDegreeBudget.fits (G.degree v) Z.card I.card Q.card T.card at fits
  change G.edgeCount ≤ G.degree v + G.edgeCountIn A.toList + G.edgeCountIn E.toList +
    L.card + 2*Q.card + I.card*T.card at total
  change G.edgeCountIn A.toList ≤ G.degree v - I.card at aCap
  change A.card = G.degree v - I.card at aSize
  change E.card = 16 - G.degree v at eSize
  change L.card = 16 - G.degree v - Z.card - Q.card - T.card at lSize
  rw [degree] at fits total aCap aSize eSize lSize
  rw [zSize] at fits lSize
  have qAndT := fits.2.1
  have tFit := fits.2.2.2.1
  have space : L.card + Q.card + T.card = 6 := by omega
  have iCap : I.card ≤ 4 := zero_isolate_cap G v avoid noMatching degree (by rw [zSize]; decide)
  have eCap := C5SmallInducedCap.nine G avoid E eSize
  have aSix : G.edgeCountIn A.toList ≤ 6 := by
    have p4 := C5NeighbourhoodDegree.no_three G v A
      (fun _ hx => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2) avoid
    have activeCap := C5NeighbourhoodEdges.at_most_vertices_and_equality G A p4
    by_contra! wide
    have equal : G.edgeCountIn A.toList = A.card := by omega
    have div := activeCap.2 equal
    omega
  by_cases tOne : T.card ≤ 1
  · have strict := small_t I.card T.card Q.card L.card _ _ iCap space tOne aCap aSix eCap
    omega
  have tTwo : 2 ≤ T.card := by omega
  have lCap : G.edgeCountIn L.toList ≤ L.card := C5ExteriorSingles.single_edge_cap G v avoid
  have cut := real_cut G v avoid
  change G.edgeCountIn E.toList ≤ G.edgeCountIn Z.toList + G.edgeCountIn L.toList +
    (∑ x ∈ Z, G.degreeIn T.toList x) + Z.card*(E.card-Z.card-T.card) at cut
  rw [zSize, eSize] at cut
  have triangle (a b c : Fin 17) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
      (named : Z = {a,b,c}) (eab : H.Adj a b) (eac : H.Adj a c) (ebc : H.Adj b c) : False := by
    have aZ : a ∈ Z := by simp [named]
    have bZ : b ∈ Z := by simp [named]
    have cZ : c ∈ Z := by simp [named]
    have zCap := G.edgeCountIn_le_pairBudget Z.toList
    rw [Finset.length_toList, pairBudget_eq, zSize] at zCap
    have cCap := cap_triangle G v avoid iCap aZ bZ cZ eab eac ebc
    have tCap : (∑ x ∈ Z, G.degreeIn T.toList x) ≤ max 3 T.card := by
      rw [named, three_sum G v a b c ab ac bc]
      exact cCap
    have bound : G.edgeCountIn E.toList ≤ 3+L.card+max 3 T.card+3*(6-T.card) := by omega
    have strict := triangle_t I.card T.card Q.card L.card _ _ iCap space tTwo tFit aCap eCap bound
    omega
  have path (a b c : Fin 17) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
      (named : Z = {a,b,c}) (eab : H.Adj a b) (absent : ¬ H.Adj a c) (ebc : H.Adj b c) : False := by
    have aZ : a ∈ Z := by simp [named]
    have bZ : b ∈ Z := by simp [named]
    have cZ : c ∈ Z := by simp [named]
    have zCap : G.edgeCountIn Z.toList ≤ 2 := by
      rw [named]
      exact path_edge_cap G a b c ab ac bc absent
    have cCap := cap_path G v avoid iCap tTwo aZ bZ cZ eab ebc
    have sumEq : (∑ x ∈ Z, G.degreeIn T.toList x) =
        (contacts G v a).card + (contacts G v b).card + (contacts G v c).card := by
      rw [named]
      exact three_sum G v a b c ab ac bc
    change (contacts G v a).card + (contacts G v b).card + (contacts G v c).card ≤ 2*T.card at cCap
    have pathCut : G.edgeCountIn E.toList ≤ G.edgeCountIn Z.toList + G.edgeCountIn L.toList +
        ((contacts G v a).card + (contacts G v b).card + (contacts G v c).card) + 3*(6-T.card) :=
      cut.trans_eq (by rw [sumEq])
    have bound : G.edgeCountIn E.toList ≤ 2+L.card+2*T.card+3*(6-T.card) := by omega
    have reduced := path_t I.card T.card Q.card L.card _ _ iCap space tTwo tFit aCap eCap bound
      (dense.trans total)
    rw [reduced.1] at total aCap aSize
    have lOne : L.card ≤ 1 := by
      by_contra! several
      have two : L.card = 2 := by omega
      have four : T.card = 4 := by omega
      have noQ : Q.card = 0 := by omega
      have lTight := G.edgeCountIn_le_pairBudget L.toList
      rw [Finset.length_toList, pairBudget_eq, two] at lTight
      rw [two, four, noQ] at total
      rw [four] at cCap
      omega
    let S := contacts G v a ∪ contacts G v c
    have rich : 2 ≤ S.card := by
      by_contra! shy
      have tinyA : (contacts G v a).card ≤ S.card := Finset.card_le_card Finset.subset_union_left
      have tinyC : (contacts G v c).card ≤ S.card := Finset.card_le_card Finset.subset_union_right
      have bCap : (contacts G v b).card ≤ T.card := count_cap G v b
      omega
    obtain ⟨U, sub, uTwo⟩ := Finset.exists_subset_card_eq rich
    obtain ⟨x, y, xy, namedU⟩ := Finset.card_eq_two.mp uTwo
    have xS : x ∈ S := sub (by simp [namedU])
    have yS : y ∈ S := sub (by simp [namedU])
    have aThree : A.card = 3 := aSize
    have off (w : Fin 17) (wm : w ∈ multiple G v) : ¬ H.Adj b w := by
      intro bw
      have unique (r : Fin 17) (rs : r ∈ S) : r = w := by
        rcases Finset.mem_union.mp rs with ra | rc
        · exact C5ZeroEdgeAttachments.coincides_with_multiple G v avoid aZ bZ
            (Finset.mem_filter.mp ra).1 wm eab (Finset.mem_filter.mp ra).2 bw iCap aThree
        · exact C5ZeroEdgeAttachments.coincides_with_multiple G v avoid cZ bZ
            (Finset.mem_filter.mp rc).1 wm (H.symmetric ebc) (Finset.mem_filter.mp rc).2 bw iCap aThree
      exact xy ((unique x xS).trans (unique y yS).symm)
    exact C5DegreeSevenPathReserve.excluded G v b avoid noMatching bZ eSize zSize aThree lOne off
  obtain ⟨a,b,c,ab,ac,bc,named⟩ := Finset.card_eq_three.mp (show Z.card = 3 from zSize)
  have az : a ∈ Z := by simp [named]
  have bz : b ∈ Z := by simp [named]
  have cz : c ∈ Z := by simp [named]
  have forced (x y z : Fin 17) (xz : x ∈ Z) (yz : y ∈ Z) (zz : z ∈ Z)
      (xy : x ≠ y) (different : x ≠ z) (distinct : y ≠ z) (absent : ¬ H.Adj x y) :
      H.Adj x z := by
    by_contra! missing
    exact C5DegreeSevenTripleReserve.excluded G v avoid dense noMatching degree {x,y,z}
      (show ({x,y,z} : Finset (Fin 17)) ⊆ Z from
        Finset.insert_subset_iff.mpr ⟨xz, Finset.insert_subset_iff.mpr ⟨yz, Finset.singleton_subset_iff.mpr zz⟩⟩)
      (by simp [xy, different, distinct])
      (C5DegreeSevenFourZeros.triple_matching H x y z absent missing)
  by_cases eab : H.Adj a b
  · by_cases eac : H.Adj a c
    · by_cases ebc : H.Adj b c
      · exact triangle a b c ab ac bc named eab eac ebc
      · exact path b a c ab.symm bc ac (by rw [named]; ext x; simp [or_left_comm])
          (H.symmetric eab) ebc eac
    · exact path a b c ab ac bc named eab eac
        (H.symmetric (forced c a b cz az bz ac.symm bc.symm ab (fun edge => eac (H.symmetric edge))))
  · have namedACB : Z = {a,c,b} := by
      rw [named]
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have edgeAC : H.Adj a c := forced a b c az bz cz ab ac bc eab
    have edgeBC : H.Adj b c := forced b a c bz az cz ab.symm bc ac (fun edge => eab (H.symmetric edge))
    have edgeCB : H.Adj c b := H.symmetric edgeBC
    exact path a c b ac ab bc.symm namedACB edgeAC eab edgeCB

end Erdos556External.C5DegreeSevenThreeZeros

#print axioms Erdos556External.C5DegreeSevenThreeZeros.excluded
