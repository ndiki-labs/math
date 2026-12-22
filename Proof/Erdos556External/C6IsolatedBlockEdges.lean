module
import all Erdos556External.C6IsolatedBlock
import Mathlib.SetTheory.Cardinal.Finite

/-! Christian Hissibini. The selected incidences are edges of an actual
subgraph on the original vertex type. Each retained edge corresponds to
one leaf. The complete block has one edge per anchor and leaf. -/
namespace Erdos556External.C6IsolatedBlockEdges

open C6IsolatedBlock SimpleGraph
set_option autoImplicit false
universe u

private def family {V I : Type u} (left right : I → V) : SimpleGraph V :=
  fromEdgeSet (Set.range fun i => s(left i, right i))

private theorem family_card {V I : Type u} (left right : I → V)
    (apart : ∀ i j, left i ≠ right j)
    (ordered : Function.Injective (fun i => (left i, right i))) :
    Nat.card (family left right).edgeSet = Nat.card I := by
  let edge (i : I) : Sym2 V := s(left i, right i)
  have injective : Function.Injective edge := by
    intro i j same
    rcases Sym2.eq_iff.mp same with ⟨hl, hr⟩ | ⟨cross, _⟩
    · exact ordered (Prod.ext hl hr)
    · exact False.elim (apart i j cross)
  have nodiag : Set.range edge \ Sym2.diagSet = Set.range edge := by
    ext e
    constructor
    · exact And.left
    · rintro ⟨i, rfl⟩
      exact ⟨⟨i, rfl⟩, by simpa only [edge, Sym2.mem_diagSet, Sym2.mk_isDiag_iff] using apart i i⟩
  change Nat.card (fromEdgeSet (Set.range edge)).edgeSet = Nat.card I
  rw [edgeSet_fromEdgeSet, nodiag]
  exact Nat.card_congr (Equiv.ofInjective edge injective).symm

private def anchor {V : Type u} (a b : V) (side : Bool) : V :=
  if side then a else b

private theorem not_leaf {V : Type u} {G : SimpleGraph V} {a b v : V}
    (hv : v = a ∨ v = b) (x : Leaf G a b) : v ≠ x.val := by
  rcases hv with rfl | rfl
  · exact x.property.1.ne
  · exact x.property.2.ne

private theorem anchor_mem {V : Type u} (a b : V) (i : Bool) :
    anchor a b i = a ∨ anchor a b i = b := by
  cases i <;> simp [anchor]

/-- The edges of the complete bipartite block spanned by the two anchors. -/
def full {V : Type u} (G : SimpleGraph V) (a b : V) : SimpleGraph V :=
  family (fun p : Bool × Leaf G a b => anchor a b p.1) (fun p => p.2.val)

theorem full_adj {V : Type u} {G : SimpleGraph V} {a b v w : V} :
    (full G a b).Adj v w ↔ Incidence G a b v w := by
  constructor
  · intro h
    have member : s(v, w) ∈ Set.range
        (fun p : Bool × Leaf G a b => s(anchor a b p.1, p.2.val)) :=
      ((fromEdgeSet_adj _).mp h).1
    obtain ⟨⟨i, x⟩, equal⟩ := member
    rcases Sym2.eq_iff.mp equal with ⟨hv, hw⟩ | ⟨hw, hv⟩
    · exact .inl ⟨hv ▸ anchor_mem a b i, hw ▸ x.property⟩
    · exact .inr ⟨hw ▸ anchor_mem a b i, hv ▸ x.property⟩
  · have incidence (x : Leaf G a b) (z : V) (root : z = a ∨ z = b) :
        (full G a b).Adj z x.val := by
      apply (fromEdgeSet_adj _).2
      refine ⟨?_, not_leaf root x⟩
      rcases root with rfl | rfl
      · exact ⟨(true, x), rfl⟩
      · exact ⟨(false, x), rfl⟩
    rintro (⟨left, leaf⟩ | ⟨right, leaf⟩)
    · exact incidence ⟨w, leaf⟩ v left
    · exact (incidence ⟨v, leaf⟩ w right).symm

/-- Retain the unique incidence chosen for each leaf. -/
def chosen {V : Type u} {G : SimpleGraph V} {a b : V} (f : Leaf G a b → V) : SimpleGraph V :=
  family f Subtype.val

/-- The half-edge count is exact, and both edge inclusions are on the original
vertex type. The agreement clause is the one needed in the union of blocks. -/
theorem chosen_subgraph {V : Type u} {G : SimpleGraph V} {a b : V} (ab : a ≠ b)
    (f : Leaf G a b → V) (atAnchor : ∀ x, f x = a ∨ f x = b) :
    chosen f ≤ full G a b ∧ full G a b ≤ G ∧
      2 * Nat.card (chosen f).edgeSet = Nat.card (full G a b).edgeSet ∧
      ∀ (x : Leaf G a b) (v : V), (chosen f).Adj v x.val → f x = v := by
  have originalCount : Nat.card (full G a b).edgeSet = 2 * Nat.card (Leaf G a b) := by
    have chooseAnchor : Function.Injective (anchor a b) := by
      intro i j equal
      cases i <;> cases j <;> simp [anchor, ab, ab.symm] at equal ⊢
    unfold full
    rw [family_card _ _ (fun i j => not_leaf (anchor_mem a b i.1) j.2)]
    · rw [Nat.card_prod]
      simp
    · intro i j equal
      exact Prod.ext (chooseAnchor (congrArg Prod.fst equal)) (Subtype.ext (congrArg Prod.snd equal))
  have selectedCount : Nat.card (chosen f).edgeSet = Nat.card (Leaf G a b) :=
    family_card f Subtype.val (fun i j => not_leaf (atAnchor i) j)
      (fun _ _ equal => Subtype.ext (congrArg Prod.snd equal))
  refine ⟨?_, ?_, by rw [selectedCount, originalCount], ?_⟩
  · apply edgeSet_subset_edgeSet.mp
    simp only [chosen, full, family, edgeSet_fromEdgeSet]
    rintro _ ⟨⟨x, rfl⟩, notDiag⟩
    refine ⟨?_, notDiag⟩
    rcases atAnchor x with left | right
    · exact ⟨(true, x), by simp [anchor, left]⟩
    · exact ⟨(false, x), by simp [anchor, right]⟩
  · apply edgeSet_subset_edgeSet.mp
    simp only [full, family, edgeSet_fromEdgeSet]
    rintro _ ⟨⟨⟨i, x⟩, rfl⟩, _⟩
    rw [mem_edgeSet]
    cases i
    · exact x.property.2
    · exact x.property.1
  · intro x v adjacent
    have membership : s(v, x.val) ∈ Set.range (fun y : Leaf G a b => s(f y, y.val)) :=
      ((fromEdgeSet_adj _).mp adjacent).1
    obtain ⟨y, equal⟩ := membership
    rcases Sym2.eq_iff.mp equal with ⟨hv, hx⟩ | ⟨swap, _⟩
    · have same : y = x := Subtype.ext hx
      subst y
      exact hv
    · exact False.elim (not_leaf (atAnchor y) x swap)

#check chosen_subgraph
#print axioms chosen_subgraph

end Erdos556External.C6IsolatedBlockEdges
