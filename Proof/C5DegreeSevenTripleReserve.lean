module
import all C5SmallInducedCap
import all C5ThreeAttachmentReserve

namespace Erdos556External.C5DegreeSevenTripleReserve

open RamseyC12 C12ShortCircumference C5ArrangeMatching
open C5NeighbourhoodReserve C5NeighbourhoodExterior C5NeighbourhoodBudget
set_option autoImplicit false

theorem excluded (G : Graph 17) (v : Fin 17) (avoid : ¬ G.ContainsCycle 5)
    (dense : 46 ≤ G.edgeCount)
    (noMatching : ∀ U : Finset (Fin 17), U.card = 9 → ¬ UniqueNeighbour (relation G) U)
    (degree : G.degree v = 7) (W : Finset (Fin 17)) (inside : W ⊆ zeroRows G v)
    (three : W.card = 3) (matching : UniqueNeighbour (relation G) W) : False := by
  classical
  let I := isolates G v
  let A := active G v
  let E := exterior G v
  let Z := zeroRows G v
  let Q := twice G v
  let T := largeRows G v
  let L := singleRows G v
  obtain ⟨fits, _, total, _, _, aSize, eSize, lSize⟩ := measured G v avoid noMatching
  change C5HighDegreeBudget.fits (G.degree v) Z.card I.card Q.card T.card at fits
  change G.edgeCount ≤ G.degree v + G.edgeCountIn A.toList + G.edgeCountIn E.toList +
    L.card + 2 * Q.card + I.card * T.card at total
  change A.card = G.degree v - I.card at aSize
  change E.card = 16 - G.degree v at eSize
  change L.card = 16 - G.degree v - Z.card - Q.card - T.card at lSize
  rw [degree] at fits total aSize eSize lSize
  have wOuter (x : Fin 17) (hx : x ∈ W) : x ∈ E :=
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp (inside hx)).1).1
  have disjoint : Disjoint (near G v) W := Finset.disjoint_left.mpr (fun x hx hw =>
    (Finset.mem_sdiff.mp (wOuter x hw)).2 (Finset.mem_insert_of_mem hx))
  have noCross (x : Fin 17) (hx : x ∈ near G v) (y : Fin 17) (hy : y ∈ W) :
      ¬ (relation G).Adj x y := by
    intro adj
    have empty := Finset.card_eq_zero.mp (Finset.mem_filter.mp (inside hy)).2
    have member : x ∈ row G v y := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2, (relation G).symmetric adj⟩
    simp [empty] at member
  have reserve :=
    C5ZeroAttachmentReserve.budget_of_matching G v avoid noMatching W disjoint noCross matching
  change 2 * G.degree v + I.card + 3 * W.card ≤ 24 at reserve
  rw [degree, three] at reserve
  have noLarge : T.card = 0 := by
    rcases fits.2.2.2.2 with zero | enough
    · exact zero
    omega
  rw [noLarge, Nat.mul_zero, Nat.add_zero] at total
  have p4 := C5NeighbourhoodDegree.no_three G v A
    (fun _ hx => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2) avoid
  have activeCap := C5NeighbourhoodEdges.at_most_vertices_and_equality G A p4
  have capA : G.edgeCountIn A.toList ≤ 6 := by
    by_contra! large
    have sizeA : A.card = 7 := by omega
    have equal : G.edgeCountIn A.toList = A.card := by omega
    have div := activeCap.2 equal
    omega
  have capE := C5SmallInducedCap.nine G avoid E eSize
  have sizeZ : 3 ≤ Z.card := by
    have card := Finset.card_le_card inside
    rw [three] at card
    exact card
  have space := fits.2.1
  omega

theorem fewer_than_five (G : Graph 17) (v : Fin 17) (avoid : ¬ G.ContainsCycle 5)
    (dense : 46 ≤ G.edgeCount)
    (noMatching : ∀ U : Finset (Fin 17), U.card = 9 → ¬ UniqueNeighbour (relation G) U)
    (degree : G.degree v = 7) : (zeroRows G v).card ≤ 4 := by
  by_contra! many
  obtain ⟨W, inside, three, matching⟩ :=
    C5ThreeAttachmentReserve.recruit G avoid (zeroRows G v) (by omega)
  exact excluded G v avoid dense noMatching degree W inside three matching

end Erdos556External.C5DegreeSevenTripleReserve

#print axioms Erdos556External.C5DegreeSevenTripleReserve.excluded
#print axioms Erdos556External.C5DegreeSevenTripleReserve.fewer_than_five
