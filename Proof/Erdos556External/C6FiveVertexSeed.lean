module
import all Erdos556External.C6BlockPropagation
import all Erdos556External.C6FiveVertexBlock
import all Erdos556External.C6BlockDisjointnessAdjacent
import all Erdos556External.C6OppositeBicliques

/-! Christian Hissibini. A five-vertex seed containing the minimum-degree
template forces its entire block to stay on those five vertices. Use the
ambient induced graph on the seed vertices to propagate the containment. -/
namespace Erdos556External.C6FiveVertexSeed

open C6ShortCyclePaths C6SquareBlocks C6StrongInduction C6MaximalBicliques SimpleGraph
set_option autoImplicit false
universe u

private theorem template_degree {V : Type u} (B : SimpleGraph V) [DecidableRel B.Adj] (f : Fin 5 ↪ V)
    (edges : ∀ a b, C6FiveVertexTemplate.adj a b → B.Adj (f a) (f b)) :
    ∀ i, 3 ≤ (B.comap f).degree i := by
  have finiteDegree : ∀ i : Fin 5, 3 ≤ Fintype.card {j : Fin 5 // C6FiveVertexTemplate.adj i j} := by
    decide
  intro i
  let send (j : {j : Fin 5 // C6FiveVertexTemplate.adj i j}) : (B.comap f).neighborSet i :=
    ⟨j.val, edges _ _ j.property⟩
  have injective : Function.Injective send := by
    intro a b equal
    exact Subtype.ext (congrArg (fun t : (B.comap f).neighborSet i=>t.val) equal)
  have size := Fintype.card_le_of_injective send injective
  rw [(B.comap f).card_neighborSet_eq_degree] at size
  exact (finiteDegree i).trans size

/-- A five-vertex seed recruits the path geometry and the local half-edge
choice of the actual block, with no global support assumption on it. -/
theorem block_of_seed {V : Type u} [Fintype V] {G : SimpleGraph V}
    (no6 : ¬ HasCycle G 6) (family : Block G) (seed : Biclique G) (member : seed ∈ family.val)
    (f : Fin 5 ↪ V) (seedInside : seed.val.support ⊆ Set.range f)
    (edges : ∀ a b, C6FiveVertexTemplate.adj a b → (graph family).Adj (f a) (f b)) :
    (StronglyInduced G (graph family) ∧ C6BlockDisjointnessAdjacent.AdjacentThroughThird (graph family)) ∧
    ∃ J : SimpleGraph V, J ≤ graph family ∧
      Nat.card (graph family).edgeSet ≤ 2 * Nat.card J.edgeSet ∧
      ∀ X : SimpleGraph V, X ≤ G → X ⊓ graph family ≤ J → AvoidsShortCyclesOn X (graph family) := by
  classical
  let H := (G.comap f).map f
  have sub : H ≤ G := map_comap_le f G
  have supported : H.support ⊆ Set.range f := by
    intro x hx
    obtain ⟨v, edge⟩ := (mem_support H).1 hx
    obtain ⟨a, _, _, first, _⟩ := (map_adj f (G.comap f) x v).1 edge
    exact ⟨a, first⟩
  have lift {x y : V} (hx : x ∈ Set.range f) (hy : y ∈ Set.range f) (edge : G.Adj x y) :
      H.Adj x y := by
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact (map_adj f (G.comap f) _ _).2 ⟨a,b,edge,rfl,rfl⟩
  have blockSub := (graph_le_allSquares family).trans (allSquares_le G)
  have inHull (a b : Fin 5) (edge : C6FiveVertexTemplate.adj a b) : H.Adj (f a) (f b) :=
    lift ⟨a,rfl⟩ ⟨b,rfl⟩ (blockSub (edges a b edge))
  have closedHull : StronglyInduced G H :=
    of_complementary_paths no6 sub (fun hx hy e => lift (supported hx) (supported hy) e)
      (C6FiveVertexRelabel.complementary_paths H f supported (template_degree H f inHull))
  have seedBelow : seed.val ≤ H := by
    intro x y edge
    exact lift (seedInside edge.mem_support_left) (seedInside edge.symm.mem_support_left) (seed.property.1.1 edge)
  have blockBelow := C6BlockPropagation.block_le closedHull family seed member seedBelow
  have blockInside : (graph family).support ⊆ Set.range f := by
    intro x hx
    obtain ⟨y, edge⟩ := (mem_support (graph family)).1 hx
    exact supported (blockBelow edge).mem_support_left
  have minimum := template_degree (graph family) f edges
  have closedBlock : StronglyInduced G (graph family) :=
    of_complementary_paths no6 blockSub (fun hx hy e => C6FiveVertexBlock.induced family f blockInside minimum hx hy e)
      (C6FiveVertexRelabel.complementary_paths (graph family) f blockInside minimum)
  have through : C6BlockDisjointnessAdjacent.AdjacentThroughThird (graph family) :=
    C6BlockDisjointnessAdjacent.accepts_stronger_paths
      (C6FiveVertexRelabel.through_third (graph family) f blockInside minimum)
  exact ⟨⟨closedBlock, through⟩, C6FiveVertexBlock.retain family no6 f blockInside minimum⟩

private def labels {V : Type u} (x a y b c : V) (distinct : [x,a,y,b,c].Nodup) : Fin 5 ↪ V where
  toFun i := [x,a,y,b,c][i.val]'(by exact i.isLt)
  inj' := by
    intro i j same
    exact Fin.ext (distinct.eq_of_getElem_eq i.isLt j.isLt same)

set_option maxHeartbeats 0 in
/-- One of the nonisolated seed configurations yields a five-vertex
block, namely the two large opposite orientations with distinct anchors. -/
theorem of_opposite_bicliques {V : Type u} [Fintype V] {G : SimpleGraph V}
    (no6 : ¬ HasCycle G 6) (family : Block G) (left right : Biclique G)
    (inLeft : left ∈ family.val) (inRight : right ∈ family.val)
    {x y a b : V} (leftShape : left.val = C6IsolatedBlockEdges.full G x a)
    (rightShape : right.val = C6IsolatedBlockEdges.full G y b)
    (xy : G.Adj x y) (ay : G.Adj a y) (bx : G.Adj b x)
    (xa : x ≠ a) (yb : y ≠ b) (ab : a ≠ b)
    (largeLeft : ∃ u v : C6IsolatedBlock.Leaf G x a, u.val ≠ y ∧ v.val ≠ y ∧ u.val ≠ v.val)
    (largeRight : ∃ u v : C6IsolatedBlock.Leaf G y b, u.val ≠ x ∧ v.val ≠ x ∧ u.val ≠ v.val) :
    (StronglyInduced G (graph family) ∧ C6BlockDisjointnessAdjacent.AdjacentThroughThird (graph family)) ∧
    ∃ J : SimpleGraph V, J ≤ graph family ∧
      Nat.card (graph family).edgeSet ≤ 2 * Nat.card J.edgeSet ∧
      ∀ X : SimpleGraph V, X ≤ G → X ⊓ graph family ≤ J → AvoidsShortCyclesOn X (graph family) := by
  classical
  obtain ⟨c,cx,cy,ca,cb,L,R⟩ := C6OppositeBicliques.leaf_sets no6 xy ay bx xa yb ab largeLeft largeRight
  let f := labels x a y b c (by simp [List.nodup_cons, xa, xy.ne, bx.ne', cx.symm, ay.ne,
    ab, ca.symm, yb, cy.symm, cb.symm])
  have xAt : x ∈ Set.range f := ⟨0,rfl⟩
  have aAt : a ∈ Set.range f := ⟨1,rfl⟩
  have yAt : y ∈ Set.range f := ⟨2,rfl⟩
  have bAt : b ∈ Set.range f := ⟨3,rfl⟩
  have cAt : c ∈ Set.range f := ⟨4,rfl⟩
  have seedInside : left.val.support ⊆ Set.range f := by
    intro v hv
    obtain ⟨w, edge⟩ := (mem_support left.val).1 hv
    rw [leftShape] at edge
    rcases C6IsolatedBlockEdges.full_adj.1 edge with ⟨rfl | rfl, _⟩ | ⟨_,leaf⟩
    · exact xAt
    · exact aAt
    · rcases (L v).1 leaf with rfl | rfl | rfl
      · exact yAt
      · exact bAt
      · exact cAt
  have leftEdge {v w : V} (root : v = x ∨ v = a) (leaf : w = y ∨ w = b ∨ w = c) :
      (graph family).Adj v w :=
    iSup_adj.2 ⟨⟨left,inLeft⟩, leftShape.symm ▸ (C6IsolatedBlockEdges.full_adj.2 (.inl ⟨root,(L w).2 leaf⟩))⟩
  have rightEdge {v w : V} (root : v = y ∨ v = b) (leaf : w = x ∨ w = a ∨ w = c) :
      (graph family).Adj v w :=
    iSup_adj.2 ⟨⟨right,inRight⟩, rightShape.symm ▸ (C6IsolatedBlockEdges.full_adj.2 (.inl ⟨root,(R w).2 leaf⟩))⟩
  have e02 : (graph family).Adj x y := leftEdge (.inl rfl) (.inl rfl)
  have e03 : (graph family).Adj x b := leftEdge (.inl rfl) (.inr (.inl rfl))
  have e04 : (graph family).Adj x c := leftEdge (.inl rfl) (.inr (.inr rfl))
  have e12 : (graph family).Adj a y := leftEdge (.inr rfl) (.inl rfl)
  have e13 : (graph family).Adj a b := leftEdge (.inr rfl) (.inr (.inl rfl))
  have e14 : (graph family).Adj a c := leftEdge (.inr rfl) (.inr (.inr rfl))
  have e24 : (graph family).Adj y c := rightEdge (.inl rfl) (.inr (.inr rfl))
  have e34 : (graph family).Adj b c := rightEdge (.inr rfl) (.inr (.inr rfl))
  apply block_of_seed no6 family left inLeft f seedInside
  intro i j edge
  fin_cases i <;> fin_cases j <;> first
    | exact e02
    | exact e03
    | exact e04
    | exact e12
    | exact e13
    | exact e14
    | exact e24
    | exact e34
    | exact e02.symm
    | exact e03.symm
    | exact e04.symm
    | exact e12.symm
    | exact e13.symm
    | exact e14.symm
    | exact e24.symm
    | exact e34.symm
    | exact (by decide : ¬ C6FiveVertexTemplate.adj _ _) edge |>.elim

#check block_of_seed
#check of_opposite_bicliques
#print axioms block_of_seed
#print axioms of_opposite_bicliques

end Erdos556External.C6FiveVertexSeed
