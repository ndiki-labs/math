module
import all Erdos556External.C6BlockClassification
import all Erdos556External.C6HalfSubgraph

/-! Christian Hissibini. Specialize the half-edge reduction to the
actual colour graph, then compose it with the small-order edge cap. -/
namespace Erdos556External.C6StructuralRamsey

open C6BlockDisjointness (BlockGraph)
open C6BlockDisjointnessAdjacent C6MaximalBicliques C6ShortCyclePaths C6SquareBlocks
open Erdos556 SimpleGraph
set_option autoImplicit false
universe u

private theorem graph_singleton {V : Type u} {G : SimpleGraph V} (family : Block G)
    (i : Biclique G) (only : family.val = {i}) : graph family = i.val := by
  have member : i ∈ family.val := by simp [only]
  apply le_antisymm
  · apply iSup_le
    intro j
    have same : j.val = i := by simpa [only] using j.property
    exact same.symm ▸ le_rfl
  · exact le_iSup (fun j : ↥family.val => j.val.val) ⟨i,member⟩

private theorem local_result {V : Type u} [Fintype V] {G : SimpleGraph V}
    (no6 : ¬ HasCycle G 6) (family : Block G) :
    Geometry G (graph family) ∧
    ∃ J : SimpleGraph V, J ≤ graph family ∧ Nat.card (graph family).edgeSet ≤ 2 * Nat.card J.edgeSet ∧
      ∀ X : SimpleGraph V, X ≤ G → X ⊓ graph family ≤ J → AvoidsShortCyclesOn X (graph family) := by
  classical
  obtain ⟨i,hi⟩ := family.property.1.1
  by_cases another : ∃ j ∈ family.val, i ≠ j
  · obtain ⟨j,hj,ij⟩ := another
    obtain ⟨geometry,choice⟩ := C6BlockClassification.nonsingleton no6 family i j hi hj ij
    exact ⟨.inr geometry,choice⟩
  have singleton : family.val = {i} := by
    ext j
    simp only [Set.mem_singleton_iff]
    constructor
    · intro member
      by_contra different
      exact another ⟨j,member,fun equal=>different equal.symm⟩
    · rintro rfl
      exact hi
  have isolated : Isolated G (graph family) :=
    (graph_singleton family i singleton).symm ▸ C6BlockMaximality.singleton_isolated family i singleton
  exact ⟨.inl isolated,C6BlockMaximality.singleton_cut no6 family i singleton⟩

/-- Every graph with no hexagon has a subgraph with no triangles or
quadrilaterals and at least half of the original number of edges. -/
theorem half_edges {V : Type u} [Fintype V] (G : SimpleGraph V) (no6 : ¬ HasCycle G 6) :
    ∃ H : SimpleGraph V, H ≤ G ∧ ¬ HasCycle H 3 ∧ ¬ HasCycle H 4 ∧
      Nat.card G.edgeSet ≤ 2 * Nat.card H.edgeSet := by
  have all (b : BlockGraph G) :
      Geometry G b.val ∧
      ∃ J : SimpleGraph V, J ≤ b.val ∧ Nat.card b.val.edgeSet ≤ 2 * Nat.card J.edgeSet ∧
        ∀ X : SimpleGraph V, X ≤ G → X ⊓ b.val ≤ J → AvoidsShortCyclesOn X b.val := by
    obtain ⟨family,equal⟩ := b.property
    rw [← equal]
    exact local_result no6 family
  exact half_subgraph G (fun b => (all b).1) (fun b => (all b).2)

/-- The actual C6 colouring theorem on K21, in the statement's Ramsey type. -/
theorem ramseyProperty : RamseyProperty 6 (4 * 6 - 3) :=
  C6HalfSubgraph.ramseyProperty (fun G no6 => half_edges G no6)

#check half_edges
#check ramseyProperty
#print axioms half_edges
#print axioms ramseyProperty

end Erdos556External.C6StructuralRamsey

