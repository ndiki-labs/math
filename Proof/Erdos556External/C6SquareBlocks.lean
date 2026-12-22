module
import all Erdos556External.C6MaximalBicliques

/-! Christian Hissibini. The actual block families in the half-subgraph
reduction. A block is a maximal edge-intersecting family of maximal
cyclic bicliques. This file proves coverage, while edge disjointness of
distinct blocks belongs to the classification argument. -/
namespace Erdos556External.C6SquareBlocks

open C6ShortCyclePaths C6MaximalBicliques SimpleGraph
set_option autoImplicit false
universe u

abbrev Biclique {V : Type u} (G : SimpleGraph V) :=
  {K : SimpleGraph V // Maximal (CyclicBiclique G) K}

def Intersecting {V : Type u} {G : SimpleGraph V} (S : Set (Biclique G)) : Prop :=
  S.Nonempty ∧ S.Pairwise fun i j => ((i.val.edgeSet) ∩ (j.val.edgeSet)).Nonempty

abbrev Block {V : Type u} (G : SimpleGraph V) :=
  {S : Set (Biclique G) // Maximal Intersecting S}

def graph {V : Type u} {G : SimpleGraph V} (B : Block G) : SimpleGraph V :=
  ⨆ i : ↥B.val, i.val.val

def allSquares {V : Type u} (G : SimpleGraph V) : SimpleGraph V :=
  ⨆ i : Biclique G, i.val

def remainder {V : Type u} (G : SimpleGraph V) : SimpleGraph V :=
  G \ allSquares G

/-- Two squares sharing an edge have a third common vertex in a
hexagon-free graph. The alternate paths are given in the same orientation. -/
theorem squares_overlap {V : Type u} {G : SimpleGraph V} (no6 : ¬ HasCycle G 6)
    {u v a b c d : V} (uv : G.Adj u v)
    (ua : G.Adj u a) (ab : G.Adj a b) (bv : G.Adj b v)
    (uc : G.Adj u c) (cd : G.Adj c d) (dv : G.Adj d v)
    (ub : u ≠ b) (av : a ≠ v) (ud : u ≠ d) (cv : c ≠ v) :
    a = c ∨ a = d ∨ b = c ∨ b = d := by
  classical
  by_contra separated
  have ac : a ≠ c := fun eq => separated (.inl eq)
  have ad : a ≠ d := fun eq => separated (.inr (.inl eq))
  have bc : b ≠ c := fun eq => separated (.inr (.inr (.inl eq)))
  have bd : b ≠ d := fun eq => separated (.inr (.inr (.inr eq)))
  exact no6 ((c6PathFact% Erdos556External.C6ShortCyclePaths.hex)
    ua ab bv dv.symm cd.symm uc.symm
    (by simp [List.nodup_cons, ua.ne, ub, uv.ne, ud, uc.ne, ab.ne, av, ad, ac,
      bv.ne, bd, bc, dv.ne', cv.symm, cd.ne']))

theorem allSquares_le {V : Type u} (G : SimpleGraph V) : allSquares G ≤ G :=
  iSup_le fun i => i.property.1.1

theorem graph_le_allSquares {V : Type u} {G : SimpleGraph V} (B : Block G) :
    graph B ≤ allSquares G :=
  iSup_le fun i => le_iSup (fun k : Biclique G => k.val) i.val

private theorem in_some_block {V : Type u} [Finite V] {G : SimpleGraph V} (i : Biclique G) :
    ∃ B : Block G, i ∈ B.val := by
  let families : Set (Set (Biclique G)) := {S | Intersecting S}
  have single : ({i} : Set (Biclique G)) ∈ families := by
    refine ⟨⟨i, by simp⟩, ?_⟩
    intro a ha b hb different
    have ai : a = i := Set.mem_singleton_iff.1 ha
    have bi : b = i := Set.mem_singleton_iff.1 hb
    exact (different (ai.trans bi.symm)).elim
  obtain ⟨S, extend, maximal⟩ := families.toFinite.exists_le_maximal single
  exact ⟨⟨S, maximal⟩, extend (by simp)⟩

/-- The block union covers exactly the edges in cyclic bicliques. -/
theorem block_union {V : Type u} [Finite V] (G : SimpleGraph V) :
    (⨆ B : Block G, graph B) = allSquares G := by
  apply le_antisymm
  · exact iSup_le graph_le_allSquares
  · apply iSup_le
    intro i
    obtain ⟨B, member⟩ := in_some_block i
    exact (le_iSup (fun j : ↥B.val => j.val.val) ⟨i, member⟩).trans
      (le_iSup (fun A : Block G => graph A) B)

/-- The residual edges are edge-disjoint from each block. -/
theorem remainder_disjoint {V : Type u} {G : SimpleGraph V} (B : Block G) :
    Disjoint (remainder G).edgeSet (graph B).edgeSet := by
  rw [Set.disjoint_left]
  intro e remain part
  revert remain part
  refine Sym2.ind (fun v w => ?_) e
  intro remain part
  have out := (sdiff_adj G (allSquares G) v w).1 ((mem_edgeSet (remainder G)).1 remain)
  exact out.2 (graph_le_allSquares B ((mem_edgeSet (graph B)).1 part))

/-- Every actual quadrilateral is absorbed by a maximal biclique, so the
residual graph is quadrilateral-free. -/
theorem remainder_no4 {V : Type u} [Finite V] (G : SimpleGraph V) :
    ¬ HasCycle (remainder G) 4 := by
  rintro ⟨vertices, injective, adjacent⟩
  have e01 : (remainder G).Adj (vertices 0) (vertices 1) := adjacent 0
  have e12 : (remainder G).Adj (vertices 1) (vertices 2) := adjacent 1
  have e23 : (remainder G).Adj (vertices 2) (vertices 3) := adjacent 2
  have e30 : (remainder G).Adj (vertices 3) (vertices 0) := adjacent 3
  have d02 : vertices 0 ≠ vertices 2 := fun h => (by decide : (0 : Fin 4) ≠ 2) (injective h)
  have d13 : vertices 1 ≠ vertices 3 := fun h => (by decide : (1 : Fin 4) ≠ 3) (injective h)
  have ambient {x y : V} (edge : (remainder G).Adj x y) : G.Adj x y :=
    ((sdiff_adj G (allSquares G) x y).1 edge).1
  obtain ⟨K, max, first, _, _, _⟩ :=
    square_extension (ambient e01) (ambient e12) (ambient e23) (ambient e30) d02 d13
  exact ((sdiff_adj G (allSquares G) _ _).1 e01).2 (iSup_adj.2 ⟨⟨K, max⟩, first⟩)

/-- Reunite the residual graph and the complete union of blocks. -/
theorem cover {V : Type u} [Finite V] (G : SimpleGraph V) :
    remainder G ⊔ (⨆ B : Block G, graph B) = G := by
  classical
  rw [block_union G]
  ext v w
  rw [sup_adj, remainder, sdiff_adj]
  constructor
  · exact fun h => h.elim And.left (fun edge=>allSquares_le G edge)
  · intro edge
    by_cases included : (allSquares G).Adj v w
    · exact .inr included
    · exact .inl ⟨edge, included⟩

#check cover
#check remainder_no4
#check squares_overlap
#print axioms cover
#print axioms remainder_no4
#print axioms squares_overlap

end Erdos556External.C6SquareBlocks
