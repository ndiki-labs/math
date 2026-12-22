module
import all Erdos556.Statement
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card

/-! Christian Hissibini, private. The rows and columns in r85,
`IMPAIRS-BLOC2-DEUX-COUPES.md`, are intersections of actual shores.
Both complements are taken in the same complete graph. -/
namespace Erdos556External.OddCutGeometry188

open Erdos556
set_option autoImplicit false

structure Cut (N : Nat) where
  left : Finset (Fin N)
  right : Finset (Fin N)
  apart : Disjoint left right

def Cut.inside {N : Nat} (cut : Cut N) : Finset (Fin N) :=
  cut.left ∪ cut.right

def Cut.outside {N : Nat} (cut : Cut N) : Finset (Fin N) :=
  Finset.univ \ cut.inside

def Cut.flip {N : Nat} (cut : Cut N) : Cut N where
  left := cut.right
  right := cut.left
  apart := cut.apart.symm

@[simp] theorem Cut.outside_flip {N : Nat} (cut : Cut N) :
    cut.flip.outside = cut.outside := by
  simp only [Cut.outside, Cut.inside, Cut.flip, Finset.union_comm]

theorem Cut.coverage {N : Nat} (cut : Cut N) :
    cut.left.card + cut.right.card + cut.outside.card = N := by
  have inside : cut.inside.card = cut.left.card + cut.right.card :=
    Finset.card_union_of_disjoint cut.apart
  have subset : cut.inside ⊆ (Finset.univ : Finset (Fin N)) :=
    Finset.subset_univ _
  have complement := Finset.card_sdiff_add_card_eq_card subset
  simp only [Finset.card_univ, Fintype.card_fin] at complement
  change cut.outside.card + cut.inside.card = N at complement
  omega

theorem Cut.row_covers {N : Nat} (cut : Cut N) (row : Finset (Fin N)) :
    row.card ≤ (row ∩ cut.left).card + (row ∩ cut.right).card + cut.outside.card := by
  classical
  have covered : row ⊆ (row ∩ cut.left ∪ row ∩ cut.right) ∪ cut.outside := by
    intro vertex inRow
    by_cases inLeft : vertex ∈ cut.left
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨inRow, inLeft⟩))
    by_cases inRight : vertex ∈ cut.right
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨inRow, inRight⟩))
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, fun present => (Finset.mem_union.mp present).elim inLeft inRight⟩)
  exact (Finset.card_le_card covered).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))

theorem Cut.mass {N : Nat} (first second : Cut N) :
    N ≤ (first.left ∩ second.left).card + (first.left ∩ second.right).card +
      (first.right ∩ second.left).card + (first.right ∩ second.right).card +
      first.outside.card + second.outside.card := by
  classical
  have firstColumn :
      (first.inside ∩ second.left).card ≤
        (first.left ∩ second.left).card + (first.right ∩ second.left).card := by
    rw [Cut.inside, Finset.union_inter_distrib_right]
    exact Finset.card_union_le _ _
  have secondColumn :
      (first.inside ∩ second.right).card ≤
        (first.left ∩ second.right).card + (first.right ∩ second.right).card := by
    rw [Cut.inside, Finset.union_inter_distrib_right]
    exact Finset.card_union_le _ _
  have count := second.row_covers first.inside
  have total := first.coverage
  rw [show first.inside.card = first.left.card + first.right.card from
    Finset.card_union_of_disjoint first.apart] at count
  omega

def Cut.missing {N : Nat} (cut : Cut N) (colour : EdgeColouring N) (c : Fin 3) :
    Finset (Fin N × Fin N) :=
  (cut.left ×ˢ cut.right).filter (fun edge => colour edge.1 edge.2 ≠ c)

theorem Cut.common_cross_edges {N : Nat} (first second : Cut N)
    (colour : EdgeColouring N) (symmetric : ∀ x y, colour x y = colour y x)
    {c d : Fin 3} (different : c ≠ d) :
    (first.left ∩ second.left).card * (first.right ∩ second.right).card +
      (first.left ∩ second.right).card * (first.right ∩ second.left).card ≤
      (first.missing colour c).card + (second.missing colour d).card := by
  classical
  let aligned := (first.left ∩ second.left) ×ˢ (first.right ∩ second.right)
  let crossed := (first.left ∩ second.right) ×ˢ (first.right ∩ second.left)
  let common := aligned ∪ crossed
  have pairType {edge : Fin N × Fin N} (present : edge ∈ common) :
      edge.1 ∈ first.left ∧ edge.2 ∈ first.right ∧
        ((edge.1 ∈ second.left ∧ edge.2 ∈ second.right) ∨
          (edge.1 ∈ second.right ∧ edge.2 ∈ second.left)) := by
    rcases Finset.mem_union.mp present with firstWay | secondWay
    · have inPair := Finset.mem_product.mp firstWay
      obtain ⟨inL, inL'⟩ := Finset.mem_inter.mp inPair.1
      obtain ⟨inR, inR'⟩ := Finset.mem_inter.mp inPair.2
      exact ⟨inL, inR, Or.inl ⟨inL', inR'⟩⟩
    · have inPair := Finset.mem_product.mp secondWay
      obtain ⟨inL, inR'⟩ := Finset.mem_inter.mp inPair.1
      obtain ⟨inR, inL'⟩ := Finset.mem_inter.mp inPair.2
      exact ⟨inL, inR, Or.inr ⟨inR', inL'⟩⟩
  have separate : Disjoint aligned crossed := by
    refine Finset.disjoint_left.mpr ?_
    intro edge along across
    exact Finset.disjoint_left.mp second.apart
      (Finset.mem_inter.mp (Finset.mem_product.mp along).1).2
      (Finset.mem_inter.mp (Finset.mem_product.mp across).1).2
  let absentFirst := fun edge : Fin N × Fin N => colour edge.1 edge.2 ≠ c
  let firstMissing := common.filter absentFirst
  let secondMissing := common.filter (fun edge => ¬ absentFirst edge)
  have partition := Finset.card_filter_add_card_filter_not (s := common) absentFirst
  change firstMissing.card + secondMissing.card = common.card at partition
  have firstBudget : firstMissing.card ≤ (first.missing colour c).card := by
    refine Finset.card_le_card ?_
    intro edge edgeMissing
    obtain ⟨present, absent⟩ := Finset.mem_filter.mp edgeMissing
    obtain ⟨inL, inR, _⟩ := pairType present
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨inL, inR⟩, absent⟩
  let orient := fun edge : Fin N × Fin N =>
    if edge.1 ∈ second.left then edge else edge.swap
  have secondBudget : secondMissing.card ≤ (second.missing colour d).card := by
    refine Finset.card_le_card_of_injOn orient ?_ ?_
    · intro edge edgeMissing
      obtain ⟨present, isColour⟩ := Finset.mem_filter.mp (show edge ∈ secondMissing from edgeMissing)
      have equal : colour edge.1 edge.2 = c := not_not.mp isColour
      rcases (pairType present).2.2 with ⟨inL', inR'⟩ | ⟨inR', inL'⟩
      · show orient edge ∈ second.missing colour d
        simp only [orient, if_pos inL', Cut.missing, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨inL', inR'⟩, fun bad => different (equal.symm.trans bad)⟩
      · have notLeft : edge.1 ∉ second.left :=
          fun inL' => Finset.disjoint_left.mp second.apart inL' inR'
        show orient edge ∈ second.missing colour d
        simp only [orient, if_neg notLeft, Prod.fst_swap, Prod.snd_swap,
          Cut.missing, Finset.mem_filter, Finset.mem_product, symmetric edge.2 edge.1]
        exact ⟨⟨inL', inR'⟩, fun bad => different (equal.symm.trans bad)⟩
    · intro a ha b hb same
      have aa := pairType (Finset.mem_filter.mp (show a ∈ secondMissing from ha)).1
      have bb := pairType (Finset.mem_filter.mp (show b ∈ secondMissing from hb)).1
      by_cases leftA : a.1 ∈ second.left <;> by_cases leftB : b.1 ∈ second.left
      · simpa only [orient, if_pos leftA, if_pos leftB] using same
      · have collision : a = b.swap := by
          simpa only [orient, if_pos leftA, if_neg leftB] using same
        have clash : a.1 = b.2 := congrArg Prod.fst collision
        exact (Finset.disjoint_left.mp first.apart (clash ▸ aa.1) bb.2.1).elim
      · have collision : a.swap = b := by
          simpa only [orient, if_neg leftA, if_pos leftB] using same
        have clash : a.2 = b.1 := congrArg Prod.fst collision
        exact (Finset.disjoint_left.mp first.apart (clash.symm ▸ bb.1) aa.2.1).elim
      · have collision : a.swap = b.swap := by
          simpa only [orient, if_neg leftA, if_neg leftB] using same
        exact Prod.ext (congrArg Prod.snd collision) (congrArg Prod.fst collision)
  have count : common.card = aligned.card + crossed.card := Finset.card_union_of_disjoint separate
  simp only [aligned, crossed, Finset.card_product] at count
  omega

#print axioms Cut.coverage
#print axioms Cut.row_covers
#print axioms Cut.mass
#print axioms Cut.common_cross_edges

end Erdos556External.OddCutGeometry188
