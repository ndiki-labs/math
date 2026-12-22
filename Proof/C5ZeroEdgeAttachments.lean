module
public meta import Lean.PrivateName
import all C5ExteriorSingles

namespace Erdos556External.C5ZeroEdgeAttachments

open RamseyC12 C12ShortCircumference C5NeighbourhoodReserve
open C5NeighbourhoodExterior C5NeighbourhoodBudget
set_option autoImplicit false

macro "edgeCycle%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C5NeighbourhoodExterior name.getId))

theorem row_inside {n : Nat} (G : Graph n) (v x : Fin n)
    (avoid : ¬ G.ContainsCycle 5) (hx : x ∈ largeRows G v) :
    row G v x ⊆ isolates G v := by
  obtain ⟨outer, large⟩ := Finset.mem_filter.mp hx
  obtain ⟨apart, far⟩ := Finset.mem_sdiff.mp outer
  have vx : v ≠ x := (Finset.mem_erase.mp apart).1.symm
  have noVX : ¬ (relation G).Adj v x := fun edge =>
    far (Finset.mem_filter.mpr ⟨Finset.mem_univ _, edge⟩)
  intro u hu
  have vu := (Finset.mem_filter.mp hu).2.1
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, vu⟩, fun b hb =>
    Bool.eq_false_of_not_eq_true
      (isolate_neighbours G v avoid noVX vx large hu b (Finset.mem_filter.mp hb).2)⟩

theorem intersects {V : Type} [DecidableEq V] (I S T : Finset V)
    (insideS : S ⊆ I) (insideT : T ⊆ I) (large : I.card < S.card + T.card) :
    ∃ a ∈ S, a ∈ T := by
  by_contra! missing
  have disjoint : Disjoint S T := Finset.disjoint_left.mpr missing
  have cap := Finset.card_le_card (Finset.union_subset insideS insideT)
  rw [Finset.card_union_of_disjoint disjoint] at cap
  omega

theorem coincides_of_shared_anchor {n : Nat} (G : Graph n) (v : Fin n)
    (avoid : ¬ G.ContainsCycle 5)
    {a b x y u : Fin n} (aZero : a ∈ zeroRows G v) (bZero : b ∈ zeroRows G v)
    (ux : u ∈ row G v x) (uy : u ∈ row G v y)
    (ab : (relation G).Adj a b) (ax : (relation G).Adj a x) (byEdge : (relation G).Adj b y) :
    x = y := by
  classical
  let H := relation G
  have aNotY : a ≠ y := by
    rintro rfl
    have zero := Finset.card_eq_zero.mp (Finset.mem_filter.mp aZero).2
    simp [zero] at uy
  have bNotX : b ≠ x := by
    rintro rfl
    have zero := Finset.card_eq_zero.mp (Finset.mem_filter.mp bZero).2
    simp [zero] at ux
  have uNear : u ∈ near G v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ux).2.1⟩
  have outside (z : Fin n) (hz : z ∈ zeroRows G v) : z ≠ u := by
    intro eq
    have hzE : z ∈ exterior G v := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1
    exact (Finset.mem_sdiff.mp hzE).2 (Finset.mem_insert_of_mem (eq.symm ▸ uNear))
  by_contra different
  exact avoid ((edgeCycle% Erdos556External.C5NeighbourhoodExterior.cycle)
    G a b y u x ab byEdge (Finset.mem_filter.mp uy).2.2
    (H.symmetric (Finset.mem_filter.mp ux).2.2) (H.symmetric ax)
    aNotY (outside a aZero) (outside b bZero) bNotX (Ne.symm different))

theorem coincides {n : Nat} (G : Graph n) (v : Fin n) (avoid : ¬ G.ContainsCycle 5)
    {a b x y : Fin n} (aZero : a ∈ zeroRows G v) (bZero : b ∈ zeroRows G v)
    (xLarge : x ∈ largeRows G v) (yLarge : y ∈ largeRows G v)
    (ab : (relation G).Adj a b) (ax : (relation G).Adj a x) (byEdge : (relation G).Adj b y)
    (iCap : (isolates G v).card ≤ 5) : x = y := by
  classical
  have xMany := (Finset.mem_filter.mp xLarge).2
  have yMany := (Finset.mem_filter.mp yLarge).2
  obtain ⟨_, ux, uy⟩ := intersects (isolates G v) (row G v x) (row G v y)
    (row_inside G v x avoid xLarge) (row_inside G v y avoid yLarge) (by omega : _)
  exact coincides_of_shared_anchor G v avoid aZero bZero ux uy ab ax byEdge

theorem coincides_with_multiple {n : Nat} (G : Graph n) (v : Fin n) (avoid : ¬ G.ContainsCycle 5)
    {a b x y : Fin n} (aZero : a ∈ zeroRows G v) (bZero : b ∈ zeroRows G v)
    (xLarge : x ∈ largeRows G v) (yMulti : y ∈ multiple G v)
    (ab : (relation G).Adj a b) (ax : (relation G).Adj a x) (byEdge : (relation G).Adj b y)
    (iCap : (isolates G v).card ≤ 4) (aSize : (active G v).card = 3) : x = y := by
  classical
  have yInside : row G v y ⊆ isolates G v := by
    intro u hu
    by_contra off
    have uv := (Finset.mem_filter.mp hu).2.1
    have uy := (relation G).symmetric (Finset.mem_filter.mp hu).2.2
    have uActive : u ∈ active G v := Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, uv⟩, off⟩
    exact C5ExteriorSingles.multi_avoids_active_three G v avoid aSize yMulti uActive uy
  have xMany := (Finset.mem_filter.mp xLarge).2
  have yMany := (Finset.mem_filter.mp yMulti).2
  obtain ⟨_, ux, uy⟩ := intersects (isolates G v) (row G v x) (row G v y)
    (row_inside G v x avoid xLarge) yInside (by omega : _)
  exact coincides_of_shared_anchor G v avoid aZero bZero ux uy ab ax byEdge

theorem adjacent_pair_cap {n : Nat} (G : Graph n) (v : Fin n) (avoid : ¬ G.ContainsCycle 5)
    {a b : Fin n} (aZero : a ∈ zeroRows G v) (bZero : b ∈ zeroRows G v)
    (ab : (relation G).Adj a b) (iCap : (isolates G v).card ≤ 5)
    (two : 2 ≤ (largeRows G v).card) :
    G.degreeIn (largeRows G v).toList a + G.degreeIn (largeRows G v).toList b ≤
      (largeRows G v).card := by
  classical
  rw [C5NeighbourhoodEdges.degree_card, C5NeighbourhoodEdges.degree_card]
  let T := largeRows G v
  let A := T.filter (fun x => G.adj a x = true)
  let B := T.filter (fun x => G.adj b x = true)
  change A.card + B.card ≤ T.card
  have aCap : A.card ≤ T.card := Finset.card_le_card (Finset.filter_subset _ _)
  have bCap : B.card ≤ T.card := Finset.card_le_card (Finset.filter_subset _ _)
  by_cases aEmpty : A = ∅
  · simpa [aEmpty] using bCap
  by_cases bEmpty : B = ∅
  · simpa [bEmpty] using aCap
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr aEmpty
  obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr bEmpty
  have common (s t : Fin n) (hs : s ∈ A) (ht : t ∈ B) : s = t := coincides G v avoid aZero bZero
    (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp ht).1 ab
    (Finset.mem_filter.mp hs).2 (Finset.mem_filter.mp ht).2 iCap
  have oneA : A.card ≤ 1 := Finset.card_le_one.mpr (fun s hs t ht =>
    (common s y hs hy).trans (common t y ht hy).symm)
  have oneB : B.card ≤ 1 := Finset.card_le_one.mpr (fun s hs t ht =>
    (common x s hx hs).symm.trans (common x t hx ht))
  change 2 ≤ T.card at two
  omega

end Erdos556External.C5ZeroEdgeAttachments

#print axioms Erdos556External.C5ZeroEdgeAttachments.coincides
#print axioms Erdos556External.C5ZeroEdgeAttachments.adjacent_pair_cap
#print axioms Erdos556External.C5ZeroEdgeAttachments.coincides_with_multiple
