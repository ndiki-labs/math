module
public meta import Lean.PrivateName
import all Erdos556External.C6BlockDisjointness
import Lean

/-! Christian Hissibini. The shared-edge argument requires short paths
through a third vertex only when the two endpoints are adjacent.
This module selects that weaker contract for the final assembly. -/
namespace Erdos556External.C6BlockDisjointnessAdjacent

open C6ShortCyclePaths C6SquareBlocks C6MaximalBicliques C6StrongInduction
open C6BlockDisjointness SimpleGraph Erdos556.OddWindows Erdos556.IndexedPaths
set_option autoImplicit false
universe u

macro "blockFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.C6BlockDisjointness name.getId))

/-- Through a specified third vertex, along a short path between the ends of an edge. -/
def AdjacentThroughThird {V : Type u} (B : SimpleGraph V) : Prop :=
  ∀ {x y z : V}, B.Adj x y → z ∈ B.support → z ≠ x → z ≠ y →
    ∃ (n : Nat) (p : Path B.Adj (n+1)), n ≤ 4 ∧
      p.vertex ⟨0, by omega⟩ = x ∧ p.vertex ⟨n, by omega⟩ = y ∧ ∃ i, p.vertex i = z

theorem accepts_stronger_paths {V : Type u} {B : SimpleGraph V}
    (through : ShortPathsThroughThird B) : AdjacentThroughThird B :=
  fun edge hz zx zy => through edge.mem_support_left edge.symm.mem_support_left hz edge.ne zx zy

private theorem le_of_shared {V : Type u} {G B C : SimpleGraph V} {x y : V}
    (closed : StronglyInduced G B) (sub : C ≤ G) (through : AdjacentThroughThird C)
    (xyB : B.Adj x y) (xyC : C.Adj x y) : C ≤ B := by
  classical
  have all {z : V} (hz : z ∈ C.support) : z ∈ B.support := by
    by_cases zx : z = x
    · exact zx.symm ▸ xyB.mem_support_left
    by_cases zy : z = y
    · exact zy.symm ▸ xyB.symm.mem_support_left
    obtain ⟨n, p, bound, first, last, i, loc⟩ := through xyC hz zx zy
    let ambient : Path G.Adj (n+1) :=
      { vertex := p.vertex, injective := p.injective, step := fun j => sub (p.step j) }
    have firstIn : ambient.vertex ⟨0, by omega⟩ ∈ B.support := first.symm ▸ xyB.mem_support_left
    have lastIn : ambient.vertex ⟨n, by omega⟩ ∈ B.support := last.symm ▸ xyB.symm.mem_support_left
    have inner : i.val < n := by
      by_contra notInner
      have fit := i.isLt
      have atEnd : i.val=n := by omega
      have endIndex : i = ⟨n, by omega⟩ := Fin.ext atEnd
      exact zy (loc.symm.trans (endIndex.symm ▸ last))
    have edge := closed n bound ambient firstIn lastIn ⟨i.val, inner⟩
    exact loc ▸ edge.mem_support_left
  intro a b adjacent
  let P : Path G.Adj 2 := ofList [a,b]
    ⟨by simp [List.nodup_cons, adjacent.ne], .cons (sub adjacent) (.single _)⟩ rfl
  exact closed 1 (by decide) P (all adjacent.mem_support_left) (all adjacent.symm.mem_support_left) 0

def Geometry {V : Type u} (G B : SimpleGraph V) : Prop :=
  Isolated G B ∨ (StronglyInduced G B ∧ AdjacentThroughThird B)

/-- Distinct graph values of classified blocks are edge-disjoint. -/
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
      have absorbed := (blockFact% Erdos556External.C6BlockDisjointness.isolated_meets_block)
        isolated family left (same.symm ▸ right)
      exact absorbed.symm.trans same
    rcases classification c with isolated | ⟨closedC, throughC⟩
    · obtain ⟨family, same⟩ := b.property
      have absorbed := (blockFact% Erdos556External.C6BlockDisjointness.isolated_meets_block)
        isolated family right (same.symm ▸ left)
      exact same.symm.trans absorbed
    have subsetB := (blockFact% Erdos556External.C6BlockDisjointness.graph_below) b
    have subsetC := (blockFact% Erdos556External.C6BlockDisjointness.graph_below) c
    exact le_antisymm (le_of_shared closedC subsetB throughB right left)
      (le_of_shared closedB subsetC throughC left right)
  exact different (Subtype.ext same)

/-- Assemble the local choices using only the corrected adjacent-endpoint property. -/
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

end Erdos556External.C6BlockDisjointnessAdjacent
