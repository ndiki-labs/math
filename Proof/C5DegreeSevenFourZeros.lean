module
import all C5DegreeSevenTripleReserve
import all C5ExteriorSideCounts
import all C5ZeroEdgeAttachments

namespace Erdos556External.C5DegreeSevenFourZeros

open RamseyC12 C12ShortCircumference C5ArrangeMatching
open C5NeighbourhoodReserve C5NeighbourhoodBudget C5ExteriorSideCounts
open scoped BigOperators
set_option autoImplicit false

theorem triple_matching {n : Nat} (H : RamseyC9.Graph n) (a b c : Fin n)
    (ab : ¬ H.Adj a b) (ac : ¬ H.Adj a c) :
    UniqueNeighbour H ({a, b, c} : Finset (Fin n)) := by
  have ba : ¬ H.Adj b a := fun edge => ab (H.symmetric edge)
  have ca : ¬ H.Adj c a := fun edge => ac (H.symmetric edge)
  intro x hx y hy z hz xy xz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;> simp_all [H.loopless]

private theorem split_matching {n : Nat} (G : Graph n) (Z : Finset (Fin n))
    (four : Z.card = 4)
    (noTriple : ∀ W ⊆ Z, W.card = 3 → ¬ UniqueNeighbour (relation G) W) :
    ∃ a b c d, a ∈ Z ∧ b ∈ Z ∧ c ∈ Z ∧ d ∈ Z ∧
      (relation G).Adj a b ∧ (relation G).Adj c d ∧
      Disjoint ({a, b} : Finset (Fin n)) {c, d} ∧ Z = {a, b} ∪ {c, d} := by
  classical
  let H := relation G
  obtain ⟨a, b, c, d, ab, ac, ad, bc, bd, cd, named⟩ := Finset.card_eq_four.mp four
  have aZ : a ∈ Z := by simp [named]
  have bZ : b ∈ Z := by simp [named]
  have cZ : c ∈ Z := by simp [named]
  have dZ : d ∈ Z := by simp [named]
  have edge (x y z : Fin n) (xZ : x ∈ Z) (yZ : y ∈ Z) (zZ : z ∈ Z)
      (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (absent : ¬ H.Adj x y) : H.Adj x z := by
    by_contra! second
    exact noTriple {x, y, z} (by simp [Finset.insert_subset_iff, xZ, yZ, zZ])
      (by simp [xy, xz, yz]) (triple_matching H x y z absent second)
  have parallel (left : H.Adj a b) (right : H.Adj c d) :
      ∃ a b c d, a ∈ Z ∧ b ∈ Z ∧ c ∈ Z ∧ d ∈ Z ∧ H.Adj a b ∧ H.Adj c d ∧
        Disjoint ({a, b} : Finset (Fin n)) {c, d} ∧ Z = {a, b} ∪ {c, d} := by
    refine ⟨a, b, c, d, aZ, bZ, cZ, dZ, left, right, ?_, ?_⟩
    · simp [ac.symm, ad.symm, bc.symm, bd.symm]
    · ext x
      simp only [named, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
  have crossed (left : H.Adj a c) (right : H.Adj b d) :
      ∃ a b c d, a ∈ Z ∧ b ∈ Z ∧ c ∈ Z ∧ d ∈ Z ∧ H.Adj a b ∧ H.Adj c d ∧
        Disjoint ({a, b} : Finset (Fin n)) {c, d} ∧ Z = {a, b} ∪ {c, d} := by
    refine ⟨a, c, b, d, aZ, cZ, bZ, dZ, left, right, ?_, ?_⟩
    · simp [ab.symm, ad.symm, bc, cd.symm]
    · ext x
      simp only [named, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
  by_cases left : H.Adj a b
  · by_cases right : H.Adj c d
    · exact parallel left right
    · exact crossed (H.symmetric (edge c d a cZ dZ aZ cd ac.symm ad.symm right))
        (H.symmetric (edge d c b dZ cZ bZ cd.symm bd.symm bc.symm (fun dc => right (H.symmetric dc))))
  · exact crossed (edge a b c aZ bZ cZ ab ac bc left)
      (edge b a d bZ aZ dZ ab.symm bd ad (fun ba => left (H.symmetric ba)))

private theorem six_edges_cap (G : Graph 17) (v : Fin 17) (avoid : ¬ G.ContainsCycle 5)
    (eSize : (exterior G v).card = 9) (zSize : (zeroRows G v).card = 4)
    (six : G.edgeCountIn (zeroRows G v).toList = 6) :
    G.edgeCountIn (exterior G v).toList ≤ 11 + (singleRows G v).card := by
  classical
  let E := exterior G v
  let Z := zeroRows G v
  let P := E \ Z
  have adjCap (x : Fin 17) (hx : x ∈ P) : G.degreeIn Z.toList x ≤ 1 := by
    have outside := (Finset.mem_sdiff.mp hx).2
    have size : (insert x Z).card = 5 := by rw [Finset.card_insert_of_notMem outside, zSize]
    have cap := C5SmallInducedCap.five G avoid (insert x Z) size
    have split := C5NeighbourhoodEdges.edge_split G {x} Z (Finset.disjoint_singleton_left.mpr outside)
    rw [Finset.singleton_union, Finset.toList_singleton] at split
    change G.edgeCountIn (insert x Z).toList = 0 + G.edgeCountIn Z.toList +
      (G.degreeIn Z.toList x + 0) at split
    rw [six] at split
    omega
  have zInE := zero_subset G v
  have split := C5NeighbourhoodEdges.edge_split G P Z
    (Finset.disjoint_sdiff (s := Z) (t := E)).symm
  rw [Finset.sdiff_union_of_subset zInE, edges_positive G v avoid, six, cut_sum] at split
  have summed := Finset.sum_le_sum (s := P) adjCap
  rw [Finset.sum_const, nsmul_eq_mul, Nat.mul_one, Finset.card_sdiff_of_subset zInE, eSize, zSize] at summed
  have lCap := C5ExteriorSingles.single_edge_cap G v avoid
  change G.edgeCountIn (singleRows G v).toList ≤ (singleRows G v).card at lCap
  omega

private theorem small_profile (i t q l a e : Nat)
    (iCap : i ≤ 4) (space : l+q+t = 5) (aCap : a ≤ 7-i) (eCap : e ≤ 20)
    (small : t ≤ 1) : 7+a+e+l+2*q+i*t < 46 := by
  have cases : t = 0 ∨ t = 1 := by omega
  rcases cases with rfl | rfl <;> omega

private theorem large_profile (i t q l a e : Nat)
    (iCap : i ≤ 4) (space : l+q+t = 5) (aCap : a ≤ 7-i)
    (eCap : e ≤ 5+l+2*t+4*(5-t)) (universal : e ≤ 20) : 7+a+e+l+2*q+i*t < 46 := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl <;> omega

private theorem clique_profile (i t q l a e : Nat)
    (iCap : i ≤ 4) (space : l+q+t = 5) (aCap : a ≤ 7-i) (eCap : e ≤ 11+l) :
    7+a+e+l+2*q+i*t < 46 := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl <;> omega

theorem excluded (G : Graph 17) (v : Fin 17) (avoid : ¬ G.ContainsCycle 5)
    (dense : 46 ≤ G.edgeCount)
    (noMatching : ∀ U : Finset (Fin 17), U.card = 9 → ¬ UniqueNeighbour (relation G) U)
    (degree : G.degree v = 7) (zSize : (zeroRows G v).card = 4) : False := by
  classical
  let E := exterior G v
  let A := active G v
  let I := isolates G v
  let Z := zeroRows G v
  let Q := twice G v
  let T := largeRows G v
  let L := singleRows G v
  obtain ⟨fits, _, total, aCap, _, _, eSize, lSize⟩ := measured G v avoid noMatching
  change C5HighDegreeBudget.fits (G.degree v) Z.card I.card Q.card T.card at fits
  change G.edgeCount ≤ G.degree v + G.edgeCountIn A.toList + G.edgeCountIn E.toList +
    L.card + 2*Q.card + I.card*T.card at total
  change G.edgeCountIn A.toList ≤ G.degree v - I.card at aCap
  change E.card = 16 - G.degree v at eSize
  change L.card = 16 - G.degree v - Z.card - Q.card - T.card at lSize
  rw [degree] at fits total aCap eSize lSize
  rw [zSize] at fits lSize
  have qAndT := fits.2.1
  have space : L.card + Q.card + T.card = 5 := by omega
  have iCap : I.card ≤ 4 := zero_isolate_cap G v avoid noMatching degree (by rw [zSize]; decide)
  by_cases small : T.card ≤ 1
  · have bound := C5SmallInducedCap.nine G avoid E eSize
    have strict := small_profile I.card T.card Q.card L.card _ _ iCap space aCap bound small
    omega
  by_cases zBound : G.edgeCountIn Z.toList ≤ 5
  · have noTriple (W : Finset (Fin 17)) (inside : W ⊆ Z) (three : W.card = 3) :
        ¬ UniqueNeighbour (relation G) W :=
      C5DegreeSevenTripleReserve.excluded G v avoid dense noMatching degree W inside three
    obtain ⟨a,b,c,d,aZ,bZ,cZ,dZ,ab,cd,pairApart,named⟩ := split_matching G Z zSize noTriple
    have capPair₁ := C5ZeroEdgeAttachments.adjacent_pair_cap G v avoid aZ bZ ab
      (iCap.trans (by decide)) (by omega : 2 ≤ T.card)
    have capPair₂ := C5ZeroEdgeAttachments.adjacent_pair_cap G v avoid cZ dZ cd
      (iCap.trans (by decide)) (by omega : 2 ≤ T.card)
    have tCap : (∑ x ∈ Z, G.degreeIn T.toList x) ≤ 2*T.card := by
      have apart (x y : Fin 17) (edge : (relation G).Adj x y) : x ≠ y :=
        fun eq => (relation G).loopless y (eq ▸ edge)
      rw [named, Finset.sum_union pairApart, Finset.sum_pair (apart a b ab),
        Finset.sum_pair (apart c d cd)]
      change G.degreeIn T.toList a + G.degreeIn T.toList b ≤ T.card at capPair₁
      change G.degreeIn T.toList c + G.degreeIn T.toList d ≤ T.card at capPair₂
      omega
    have bound := real_cut G v avoid
    change G.edgeCountIn E.toList ≤ G.edgeCountIn Z.toList + G.edgeCountIn L.toList +
      (∑ x ∈ Z, G.degreeIn T.toList x) + Z.card*(E.card-Z.card-T.card) at bound
    rw [zSize, eSize] at bound
    have lCap : G.edgeCountIn L.toList ≤ L.card := C5ExteriorSingles.single_edge_cap G v avoid
    have cap : G.edgeCountIn E.toList ≤ 5+L.card+2*T.card+4*(5-T.card) := by omega
    have strict := large_profile I.card T.card Q.card L.card _ _ iCap space aCap cap
      (C5SmallInducedCap.nine G avoid E eSize)
    omega
  have choose := G.edgeCountIn_le_pairBudget Z.toList
  rw [Finset.length_toList, pairBudget_eq, zSize] at choose
  have six : G.edgeCountIn Z.toList = 6 := by omega
  have cap := six_edges_cap G v avoid eSize zSize six
  change G.edgeCountIn E.toList ≤ 11 + L.card at cap
  have strict := clique_profile I.card T.card Q.card L.card _ _ iCap space aCap cap
  omega

end Erdos556External.C5DegreeSevenFourZeros

#print axioms Erdos556External.C5DegreeSevenFourZeros.excluded
