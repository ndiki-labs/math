module
import all Erdos556External.C6HalfCut
import all Erdos556External.C6SquareBlocks

/-! Christian Hissibini. Assemble disjoint block contributions with a
bipartite cut of the residual graph. The block decomposition and the
nonisolated block choices are explicit inputs. -/
namespace Erdos556External.C6HalfSubgraphAssembly

open C6ShortCyclePaths C6MaximalBicliques SimpleGraph
open scoped BigOperators
set_option autoImplicit false
universe u v

private theorem card_iSup {V : Type u} [Fintype V] {I : Type v} [Fintype I]
    (P : I → SimpleGraph V) (disjoint : Pairwise fun i j => Disjoint (P i).edgeSet (P j).edgeSet) :
    Nat.card (⨆ i, P i).edgeSet = ∑ i : I, Nat.card (P i).edgeSet := by
  classical
  have union : (⨆ i, P i).edgeFinset = (Finset.univ : Finset I).biUnion (fun i => (P i).edgeFinset) := by
    ext e
    simp [edgeSet_iSup]
  have separate : (↑(Finset.univ : Finset I) : Set I).PairwiseDisjoint
      (fun i => (P i).edgeFinset) := by
    intro i _ j _ different
    change Disjoint (P i).edgeFinset (P j).edgeFinset
    rw [Finset.disjoint_left]
    intro e hi hj
    exact (Set.disjoint_left.1 (disjoint different)) (mem_edgeFinset.1 hi) (mem_edgeFinset.1 hj)
  simp only [Nat.card_eq_fintype_card, card_edgeSet]
  rw [union, Finset.card_biUnion separate]

/-- Each original edge lies in at most one part. The distinguished part
is the residual graph, and each other part supplies its certified local
choice through an explicit hypothesis. -/
theorem assemble {V : Type u} [Fintype V] {I : Type v} [Fintype I]
    (P : Option I → SimpleGraph V)
    (disjoint : Pairwise fun i j => Disjoint (P i).edgeSet (P j).edgeSet)
    (residual : ¬ HasCycle (P none) 4)
    (blocks : ∀ i : I, ∃ J : SimpleGraph V, J ≤ P (some i) ∧
      Nat.card (P (some i)).edgeSet ≤ 2 * Nat.card J.edgeSet ∧
      ∀ X : SimpleGraph V, X ≤ (⨆ j, P j) → X ⊓ P (some i) ≤ J →
        AvoidsShortCyclesOn X (P (some i))) :
    ∃ H : SimpleGraph V, H ≤ (⨆ i, P i) ∧ ¬ HasCycle H 3 ∧ ¬ HasCycle H 4 ∧
      Nat.card (⨆ i, P i).edgeSet ≤ 2 * Nat.card H.edgeSet := by
  classical
  obtain ⟨label, halfResidual⟩ := C6HalfCut.exists_half_cut (P none)
  let J (i : I) := Classical.choose (blocks i)
  have choice (i : I) := Classical.choose_spec (blocks i)
  let selected : Option I → SimpleGraph V
    | none => C6HalfCut.cut (P none) label
    | some i => J i
  let H := ⨆ i, selected i
  have small (i : Option I) : selected i ≤ P i := by
    cases i with
    | none => exact C6HalfCut.cut_le _ _
    | some i => exact (choice i).1
  have sub : H ≤ (⨆ i, P i) := iSup_mono small
  have respects (i : Option I) : H ⊓ P i ≤ selected i := by
    intro v w edge
    have joined : H.Adj v w ∧ (P i).Adj v w := edge
    obtain ⟨j, picked⟩ := iSup_adj.1 joined.1
    by_cases same : i = j
    · subst j
      exact picked
    · exact False.elim ((Set.disjoint_left.1 (disjoint same))
        ((mem_edgeSet (P i)).2 joined.2) ((mem_edgeSet (P j)).2 (small j picked)))
  have localSafe (i : I) : AvoidsShortCyclesOn H (P (some i)) :=
    (choice i).2.2 H sub (respects (some i))
  have allResidual {x y : V} (xy : H.Adj x y) (noBlock : ∀ i : I, ¬ (P (some i)).Adj x y) :
      (C6HalfCut.cut (P none) label).Adj x y := by
    obtain ⟨i, picked⟩ := iSup_adj.1 xy
    cases i with
    | none => exact picked
    | some i => exact False.elim (noBlock i (small (some i) picked))
  have triangle_edge {x y z : V} (xy : H.Adj x y) (yz : H.Adj y z) (zx : H.Adj z x) :
      ∀ i : I, ¬ (P (some i)).Adj x y :=
    fun i part => (localSafe i).1 part xy yz zx
  have quad_edge {x y z w : V} (xy : H.Adj x y) (yz : H.Adj y z) (zw : H.Adj z w)
      (wx : H.Adj w x) (xz : x ≠ z) (yw : y ≠ w) : ∀ i : I, ¬ (P (some i)).Adj x y :=
    fun i part => (localSafe i).2 part xy yz zw wx xz yw
  have no3 : ¬ HasCycle H 3 := by
    rintro ⟨vertices, _, adjacent⟩
    have e01 : H.Adj (vertices 0) (vertices 1) := adjacent 0
    have e12 : H.Adj (vertices 1) (vertices 2) := adjacent 1
    have e20 : H.Adj (vertices 2) (vertices 0) := adjacent 2
    exact C6HalfCut.no_triangle
      (allResidual e01 (triangle_edge e01 e12 e20))
      (allResidual e12 (triangle_edge e12 e20 e01))
      (allResidual e20 (triangle_edge e20 e01 e12))
  have no4 : ¬ HasCycle H 4 := by
    rintro ⟨vertices, injective, adjacent⟩
    have e01 : H.Adj (vertices 0) (vertices 1) := adjacent 0
    have e12 : H.Adj (vertices 1) (vertices 2) := adjacent 1
    have e23 : H.Adj (vertices 2) (vertices 3) := adjacent 2
    have e30 : H.Adj (vertices 3) (vertices 0) := adjacent 3
    have d02 : vertices 0 ≠ vertices 2 := fun eq => (by decide : (0 : Fin 4) ≠ 2) (injective eq)
    have d13 : vertices 1 ≠ vertices 3 := fun eq => (by decide : (1 : Fin 4) ≠ 3) (injective eq)
    have part01 := allResidual e01 (quad_edge e01 e12 e23 e30 d02 d13)
    have part12 := allResidual e12 (quad_edge e12 e23 e30 e01 d13 d02.symm)
    have part23 := allResidual e23 (quad_edge e23 e30 e01 e12 d02.symm d13.symm)
    have part30 := allResidual e30 (quad_edge e30 e01 e12 e23 d13.symm d02)
    apply residual
    refine ⟨vertices, injective, ?_⟩
    intro i
    fin_cases i
    · exact C6HalfCut.cut_le _ _ part01
    · exact C6HalfCut.cut_le _ _ part12
    · exact C6HalfCut.cut_le _ _ part23
    · exact C6HalfCut.cut_le _ _ part30
  have chosenDisjoint : Pairwise fun i j => Disjoint (selected i).edgeSet (selected j).edgeSet := by
    intro i j different
    exact (disjoint different).mono (edgeSet_subset_edgeSet.2 (small i)) (edgeSet_subset_edgeSet.2 (small j))
  have retained (i : Option I) : Nat.card (P i).edgeSet ≤ 2 * Nat.card (selected i).edgeSet := by
    cases i with
    | none => exact halfResidual
    | some i => exact (choice i).2.1
  refine ⟨H, sub, no3, no4, ?_⟩
  change Nat.card (⨆ i, P i).edgeSet ≤ 2 * Nat.card (⨆ i, selected i).edgeSet
  rw [card_iSup P disjoint, card_iSup selected chosenDisjoint, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => retained i)

/-- The actual square blocks cover all nonresidual edges. The two
remaining inputs are disjointness and appropriate block cuts. -/
theorem from_block_cuts {V : Type u} [Fintype V] (G : SimpleGraph V)
    (disjointBlocks : Pairwise fun b c : C6SquareBlocks.Block G =>
      Disjoint (C6SquareBlocks.graph b).edgeSet (C6SquareBlocks.graph c).edgeSet)
    (cuts : ∀ b : C6SquareBlocks.Block G, ∃ J : SimpleGraph V, J ≤ C6SquareBlocks.graph b ∧
      Nat.card (C6SquareBlocks.graph b).edgeSet ≤ 2 * Nat.card J.edgeSet ∧
      ∀ X : SimpleGraph V, X ≤ G → X ⊓ C6SquareBlocks.graph b ≤ J →
        AvoidsShortCyclesOn X (C6SquareBlocks.graph b)) :
    ∃ H : SimpleGraph V, H ≤ G ∧ ¬ HasCycle H 3 ∧ ¬ HasCycle H 4 ∧
      Nat.card G.edgeSet ≤ 2 * Nat.card H.edgeSet := by
  classical
  letI : Fintype (C6SquareBlocks.Block G) := Fintype.ofFinite _
  let P : Option (C6SquareBlocks.Block G) → SimpleGraph V
    | none => C6SquareBlocks.remainder G
    | some b => C6SquareBlocks.graph b
  have covered : (⨆ i, P i) = G := by
    calc
      _ = C6SquareBlocks.remainder G ⊔ (⨆ b : C6SquareBlocks.Block G, C6SquareBlocks.graph b) := by
        ext v w
        rw [iSup_adj, sup_adj, iSup_adj]
        constructor
        · rintro ⟨option, edge⟩
          cases option with
          | none => exact .inl edge
          | some b => exact .inr ⟨b, edge⟩
        · rintro (edge | ⟨b, edge⟩)
          · exact ⟨none, edge⟩
          · exact ⟨some b, edge⟩
      _ = G := C6SquareBlocks.cover G
  have disjointPieces : Pairwise fun i j => Disjoint (P i).edgeSet (P j).edgeSet := by
    intro i j different
    cases i <;> cases j
    · exact (different rfl).elim
    · exact C6SquareBlocks.remainder_disjoint _
    · exact (C6SquareBlocks.remainder_disjoint _).symm
    · exact disjointBlocks (fun h => different (congrArg Option.some h))
  have fromCuts := assemble P disjointPieces (C6SquareBlocks.remainder_no4 G)
  rw [covered] at fromCuts
  exact fromCuts cuts

#check from_block_cuts
#print axioms from_block_cuts

end Erdos556External.C6HalfSubgraphAssembly
