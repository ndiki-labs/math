module
import all Erdos556External.C6HalfSubgraphAssembly
import all Erdos556External.C6StrongInduction

/-! Christian Hissibini. Index the final partition by block graphs,
so distinct descriptions of the same block graph count only once.
The geometric classification remains an explicit premise. -/
namespace Erdos556External.C6BlockDisjointness

open C6ShortCyclePaths C6SquareBlocks C6MaximalBicliques C6StrongInduction SimpleGraph
set_option autoImplicit false
universe u

abbrev BlockGraph {V : Type u} (G : SimpleGraph V) :=
  {B : SimpleGraph V // ∃ family : Block G, graph family = B}

/-- The consequences of classification needed to prove edge disjointness. -/
def Geometry {V : Type u} (G B : SimpleGraph V) : Prop :=
  Isolated G B ∨ (StronglyInduced G B ∧ ShortPathsThroughThird B)

private theorem isolated_meets_biclique {V : Type u} {G B : SimpleGraph V}
    (isolated : Isolated G B) (j : Biclique G)
    (share : (B.edgeSet ∩ j.val.edgeSet).Nonempty) : j.val = B := by
  obtain ⟨e, left, right⟩ := share
  revert left right
  refine Sym2.ind (fun x y => ?_) e
  intro left right
  exact isolated.2 j.val j.property ((mem_edgeSet B).1 left) ((mem_edgeSet j.val).1 right)

private theorem isolated_meets_block {V : Type u} {G B : SimpleGraph V}
    (isolated : Isolated G B) (family : Block G) {x y : V}
    (left : B.Adj x y) (right : (graph family).Adj x y) : graph family = B := by
  obtain ⟨member, shared⟩ := iSup_adj.1 right
  let i : Biclique G := member.val
  have actual : i.val = B :=
    isolated_meets_biclique isolated i ⟨s(x,y), (mem_edgeSet B).2 left, (mem_edgeSet i.val).2 shared⟩
  apply le_antisymm
  · apply iSup_le
    intro j
    by_cases equal : i = j.val
    · have same : j.val.val = B := (congrArg Subtype.val equal).symm.trans actual
      rw [same] <;> exact le_rfl
    have touch := family.property.1.2 member.property j.property equal
    change (i.val.edgeSet ∩ j.val.val.edgeSet).Nonempty at touch
    rw [actual] at touch
    have same := isolated_meets_biclique isolated j.val touch
    rw [same] <;> exact le_rfl
  · rw [← actual]
    exact le_iSup (fun j : ↥family.val => j.val.val) member

private theorem graph_below {V : Type u} {G : SimpleGraph V} (b : BlockGraph G) : b.val ≤ G := by
  obtain ⟨family, same⟩ := b.property
  rw [← same]
  exact (graph_le_allSquares family).trans (allSquares_le G)

/-- Distinct actual block graphs have disjoint edge sets once their
classification supplies isolation or the two path properties. -/
theorem pairwise_disjoint {V : Type u} {G : SimpleGraph V}
    (classification : ∀ b : BlockGraph G, Geometry G b.val) :
    Pairwise fun b c : BlockGraph G => Disjoint b.val.edgeSet c.val.edgeSet := by
  intro b c different
  rw [Set.disjoint_left]
  intro e belongsB belongsC
  revert belongsB belongsC
  refine Sym2.ind (fun x y => ?_) e
  intro belongsB belongsC
  have left := (mem_edgeSet b.val).1 belongsB
  have right := (mem_edgeSet c.val).1 belongsC
  have same : b.val = c.val := by
    rcases classification b with isolated | ⟨closedB, throughB⟩
    · obtain ⟨family, same⟩ := c.property
      exact ((isolated_meets_block isolated family left (same.symm ▸ right)).symm).trans same
    rcases classification c with isolated | ⟨closedC, throughC⟩
    · obtain ⟨family, same⟩ := b.property
      exact same.symm.trans (isolated_meets_block isolated family right (same.symm ▸ left))
    exact le_antisymm
      (le_of_shared_edge closedC (graph_below b) throughB right left)
      (le_of_shared_edge closedB (graph_below c) throughC left right)
  exact different (Subtype.ext same)

/-- Assemble the residual cut and one local choice from each distinct block graph. -/
theorem half_subgraph {V : Type u} [Fintype V] (G : SimpleGraph V)
    (classification : ∀ b : BlockGraph G, Geometry G b.val)
    (cuts : ∀ b : BlockGraph G, ∃ J : SimpleGraph V, J ≤ b.val ∧
      Nat.card b.val.edgeSet ≤ 2 * Nat.card J.edgeSet ∧
      ∀ X : SimpleGraph V, X ≤ G → X ⊓ b.val ≤ J → AvoidsShortCyclesOn X b.val) :
    ∃ H : SimpleGraph V, H ≤ G ∧ ¬ HasCycle H 3 ∧ ¬ HasCycle H 4 ∧
      Nat.card G.edgeSet ≤ 2 * Nat.card H.edgeSet := by
  classical
  letI : Fintype (BlockGraph G) := Fintype.ofFinite _
  let P : Option (BlockGraph G) → SimpleGraph V
    | none => remainder G
    | some b => b.val
  have sameUnion : (⨆ b : BlockGraph G, b.val) = (⨆ family : Block G, graph family) := by
    apply le_antisymm <;> apply iSup_le
    · intro b
      obtain ⟨family, same⟩ := b.property
      rw [← same]
      exact le_iSup (fun family : Block G => graph family) family
    · intro family
      exact le_iSup (fun b : BlockGraph G => b.val) ⟨graph family, family, rfl⟩
  have covered : (⨆ i, P i) = G := by
    calc
      _ = remainder G ⊔ (⨆ b : BlockGraph G, b.val) := by
        ext x y
        rw [iSup_adj, sup_adj, iSup_adj]
        constructor
        · rintro ⟨index, edge⟩
          cases index with
          | none => exact .inl edge
          | some b => exact .inr ⟨b, edge⟩
        · rintro (edge | ⟨b, edge⟩)
          · exact ⟨none, edge⟩
          · exact ⟨some b, edge⟩
      _ = G := by rw [sameUnion, cover]
  have remainderDisjoint (b : BlockGraph G) : Disjoint (remainder G).edgeSet b.val.edgeSet := by
    obtain ⟨family, same⟩ := b.property
    rw [← same]
    exact remainder_disjoint family
  have disjointPieces : Pairwise fun i j => Disjoint (P i).edgeSet (P j).edgeSet := by
    intro i j different
    cases i <;> cases j
    · exact (different rfl).elim
    · exact remainderDisjoint _
    · exact (remainderDisjoint _).symm
    · exact pairwise_disjoint classification (fun eq => different (congrArg Option.some eq))
  have assembled := C6HalfSubgraphAssembly.assemble P disjointPieces (remainder_no4 G)
  rw [covered] at assembled
  exact assembled cuts

#check pairwise_disjoint
#check half_subgraph
#print axioms pairwise_disjoint
#print axioms half_subgraph

end Erdos556External.C6BlockDisjointness
