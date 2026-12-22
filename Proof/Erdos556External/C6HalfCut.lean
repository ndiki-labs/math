module
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite

/-! Christian Hissibini. A two-side cut retaining at least half the
edges of the residual graph. A largest cut is locally maximal under
flipping the side of a single vertex. -/
namespace Erdos556External.C6HalfCut

open SimpleGraph
open scoped BigOperators
set_option autoImplicit false
universe u

def cut {V : Type u} (G : SimpleGraph V) (label : V → Bool) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ label x ≠ label y
  symm := ⟨fun _ _ edge => ⟨edge.1.symm, edge.2.symm⟩⟩
  loopless := ⟨fun _ edge => G.irrefl edge.1⟩

theorem cut_le {V : Type u} (G : SimpleGraph V) (label : V → Bool) : cut G label ≤ G :=
  fun _ _ edge => edge.1

theorem no_triangle {V : Type u} {G : SimpleGraph V} {label : V → Bool} {x y z : V}
    (xy : (cut G label).Adj x y) (yz : (cut G label).Adj y z)
    (zx : (cut G label).Adj z x) : False := by
  have first := xy.2
  have second := yz.2
  have third := zx.2
  cases hx : label x <;> cases hy : label y <;> cases hz : label z <;> simp_all

private def flip {V : Type u} [DecidableEq V] (label : V → Bool) (x : V) (y : V) : Bool :=
  if y = x then !label y else label y

private theorem survives_deletion {V : Type u} [Fintype V] [DecidableEq V] (K : SimpleGraph V)
    [DecidableRel K.Adj] (x : V) :
    (K.induce ({x} : Set V)ᶜ).edgeFinset.card + K.degree x = K.edgeFinset.card := by
  rw [K.card_edgeFinset_induce_compl_singleton, K.card_edgeFinset_deleteIncidenceSet]
  exact Nat.sub_add_cancel (K.degree_le_card_edgeFinset x)

/-- Existence of a bipartite edge cut of size at least half the original graph. -/
theorem exists_half_cut {V : Type u} [Fintype V] (G : SimpleGraph V) :
    ∃ label : V → Bool, Nat.card G.edgeSet ≤ 2 * Nat.card (cut G label).edgeSet := by
  classical
  let size (p : V → Bool) := (cut G p).edgeFinset.card
  obtain ⟨label, _, maximum⟩ := Finset.exists_max_image (Finset.univ : Finset (V → Bool)) size
    ⟨fun _ => false, Finset.mem_univ _⟩
  let H := cut G label
  have localOptimum (x : V) : G.degree x ≤ 2 * H.degree x := by
    let p := flip label x
    let K := cut G p
    let s : Set V := ({x} : Set V)ᶜ
    have outside : H.induce s = K.induce s := by
      ext v w
      have hv : v.val ≠ x := v.property
      have hw : w.val ≠ x := w.property
      change (G.Adj v.val w.val ∧ label v.val ≠ label w.val) ↔
        (G.Adj v.val w.val ∧ p v.val ≠ p w.val)
      simp [p, flip, hv, hw]
    have hCount : (H.induce s).edgeFinset.card + H.degree x = H.edgeFinset.card :=
      survives_deletion H x
    have kCount : (K.induce s).edgeFinset.card + K.degree x = K.edgeFinset.card :=
      survives_deletion K x
    have countsOutside : (H.induce s).edgeFinset.card = (K.induce s).edgeFinset.card := by
      have same := congrArg (fun A : SimpleGraph ↥s => Nat.card A.edgeSet) outside
      simpa only [Nat.card_eq_fintype_card, card_edgeSet] using same
    have sizeOrder : K.edgeFinset.card ≤ H.edgeFinset.card :=
      maximum p (Finset.mem_univ _)
    have flipsDecision (y : V) (xy : G.Adj x y) :
        K.Adj x y ↔ ¬ H.Adj x y := by
      have different : y ≠ x := xy.ne'
      change (G.Adj x y ∧ p x ≠ p y) ↔ ¬ (G.Adj x y ∧ label x ≠ label y)
      cases first : label x <;> cases second : label y <;> simp [p, flip, different, xy, first, second]
    have separate : Disjoint (H.neighborFinset x) (K.neighborFinset x) := by
      rw [Finset.disjoint_left]
      intro y hy ky
      have edge := (H.mem_neighborFinset x y).1 hy
      have switched := (K.mem_neighborFinset x y).1 ky
      exact (flipsDecision y (cut_le G label edge)).1 switched edge
    have cover : H.neighborFinset x ∪ K.neighborFinset x = G.neighborFinset x := by
      ext y
      simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset]
      by_cases xy : G.Adj x y
      · simp only [xy, iff_true, flipsDecision y xy]
        exact Classical.em (H.Adj x y)
      · exact ⟨fun h => h.elim (fun edge => cut_le G label edge)
          (fun edge => cut_le G p edge), fun h => (xy h).elim⟩
    have incident : H.degree x + K.degree x = G.degree x := by
      change (H.neighborFinset x).card + (K.neighborFinset x).card = (G.neighborFinset x).card
      rw [← Finset.card_union_of_disjoint separate, cover]
    omega
  have sum : (∑ x : V, G.degree x) ≤ ∑ x : V, 2 * H.degree x :=
    Finset.sum_le_sum (fun x _ => localOptimum x)
  rw [← Finset.mul_sum, G.sum_degrees_eq_twice_card_edges, H.sum_degrees_eq_twice_card_edges] at sum
  refine ⟨label, ?_⟩
  change Nat.card G.edgeSet ≤ 2 * Nat.card H.edgeSet
  simp only [Nat.card_eq_fintype_card, card_edgeSet]
  omega

#check exists_half_cut
#print axioms exists_half_cut

end Erdos556External.C6HalfCut
