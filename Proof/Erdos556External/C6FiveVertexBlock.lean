module
import all Erdos556External.C6BlockMaximality
import all Erdos556External.C6FiveVertexRelabel

/-! Christian Hissibini. A four-vertex square within the support of a
five-vertex block meets every cyclic biclique in the block. A square
completed by an ambient chord is therefore absorbed by maximality. -/
namespace Erdos556External.C6FiveVertexBlock

open C6ShortCyclePaths C6MaximalBicliques C6SquareBlocks SimpleGraph
set_option autoImplicit false
universe u

private def atLeastTwo (tag : Fin 5 → Fin 3) (side : Fin 3) : Prop :=
  ∃ x y : Fin 5, x ≠ y ∧ tag x = side ∧ tag y = side

private def across (tag : Fin 5 → Fin 3) (x y : Fin 5) : Prop :=
  (tag x = 1 ∧ tag y = 2) ∨ (tag x = 2 ∧ tag y = 1)

private instance (tag : Fin 5 → Fin 3) (side : Fin 3) : Decidable (atLeastTwo tag side) :=
  inferInstanceAs (Decidable (∃ x y : Fin 5, x ≠ y ∧ tag x = side ∧ tag y = side))

private instance (tag : Fin 5 → Fin 3) (x y : Fin 5) : Decidable (across tag x y) :=
  inferInstanceAs (Decidable ((tag x = 1 ∧ tag y = 2) ∨ (tag x = 2 ∧ tag y = 1)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checked_tags : ∀ tag : Fin 5 → Fin 3, atLeastTwo tag 1 → atLeastTwo tag 2 →
    across tag 0 1 ∨ across tag 1 2 ∨ across tag 2 3 ∨ across tag 3 0 := by
  decide

private theorem touches_square {V : Type u} {G : SimpleGraph V} (block : Block G) (f : Fin 5 ↪ V)
    (inside : (graph block).support ⊆ Set.range f) (i : Biclique G) (member : i ∈ block.val) :
    i.val.Adj (f 0) (f 1) ∨ i.val.Adj (f 1) (f 2) ∨
      i.val.Adj (f 2) (f 3) ∨ i.val.Adj (f 3) (f 0) := by
  classical
  obtain ⟨_, L, R, disjoint, left, right, shape⟩ := i.property.1
  let tag (j : Fin 5) : Fin 3 := if f j ∈ L then 1 else if f j ∈ R then 2 else 0
  have leftTag (j : Fin 5) : tag j = 1 ↔ f j ∈ L := by
    by_cases l : f j ∈ L <;> by_cases r : f j ∈ R <;> simp [tag, l, r]
  have rightTag (j : Fin 5) : tag j = 2 ↔ f j ∈ R := by
    by_cases l : f j ∈ L
    · simp [tag, l, Set.disjoint_left.1 disjoint l]
    · by_cases r : f j ∈ R <;> simp [tag, l, r]
  have supported {v w : V} (edge : i.val.Adj v w) : v ∈ Set.range f :=
    inside ((mem_support (graph block)).2 ⟨w, iSup_adj.2 ⟨⟨i, member⟩, edge⟩⟩)
  have enough (S : Set V) (side : Fin 3) (two : S.Nontrivial) (present : S ⊆ Set.range f)
      (coded : ∀ j : Fin 5, f j ∈ S → tag j = side) : atLeastTwo tag side := by
    obtain ⟨a, ha, b, hb, ab⟩ := two
    obtain ⟨u, hu⟩ := present ha
    obtain ⟨v, hv⟩ := present hb
    have different : u ≠ v := fun equal => ab (hu.symm.trans ((congrArg f equal).trans hv))
    exact ⟨u, v, different, coded u (hu.symm ▸ ha), coded v (hv.symm ▸ hb)⟩
  have Lrange : L ⊆ Set.range f := by
    intro u hu
    obtain ⟨w, hw, _, _, _⟩ := right
    exact supported ((shape u w).2 (.inl ⟨hu, hw⟩))
  have Rrange : R ⊆ Set.range f := by
    intro u hu
    obtain ⟨w, hw, _, _, _⟩ := left
    exact supported ((shape u w).2 (.inr ⟨hw, hu⟩))
  have flag {u v : Fin 5} (h : across tag u v) : i.val.Adj (f u) (f v) := by
    rcases h with ⟨left, right⟩ | ⟨right, left⟩
    · exact (shape (f u) (f v)).2 (.inl ⟨(leftTag u).1 left, (rightTag v).1 right⟩)
    · exact (shape (f u) (f v)).2 (.inr ⟨(leftTag v).1 left, (rightTag u).1 right⟩)
  have someEdge := checked_tags tag (enough L 1 left Lrange (fun j => (leftTag j).2))
    (enough R 2 right Rrange (fun j => (rightTag j).2))
  rcases someEdge with h | h | h | h
  · exact .inl (flag h)
  · exact .inr (.inl (flag h))
  · exact .inr (.inr (.inl (flag h)))
  · exact .inr (.inr (.inr (flag h)))

/-- Every ambient edge between supported vertices is already in a
five-vertex, minimum-degree-three block. -/
theorem induced {V : Type u} [Finite V] {G : SimpleGraph V} (block : Block G)
    [DecidableRel (graph block).Adj] (f : Fin 5 ↪ V) (inside : (graph block).support ⊆ Set.range f)
    (minimum : ∀ i, 3 ≤ ((graph block).comap f).degree i) {x y : V}
    (hx : x ∈ (graph block).support) (hy : y ∈ (graph block).support) (xy : G.Adj x y) :
    (graph block).Adj x y := by
  classical
  by_contra absent
  have paths := C6FiveVertexRelabel.complementary_paths (graph block) f inside minimum
  obtain ⟨P, starts, ends⟩ := paths 3 (by decide) (by decide) hy hx xy.ne'
  have support (j : Fin 4) : P.vertex j ∈ (graph block).support := by
    fin_cases j
    · exact (P.step 0).mem_support_left
    · exact (P.step 1).mem_support_left
    · exact (P.step 2).mem_support_left
    · exact (P.step 2).symm.mem_support_left
  let position (j : Fin 4) : Fin 5 := Classical.choose (inside (support j))
  have located (j : Fin 4) : f (position j) = P.vertex j := Classical.choose_spec (inside (support j))
  have distinct : Function.Injective position := by
    intro j k equal
    exact P.injective ((located j).symm.trans ((congrArg f equal).trans (located k)))
  let pairs : List (Fin 5 × Fin 5) := [(0,position 3),(1,position 0),(2,position 1),(3,position 2)]
  have axes : (pairs.map Prod.fst).Nodup := by simp [pairs]
  have targets : (pairs.map Prod.snd).Nodup := by
    change ([3,0,1,2].map position).Nodup
    exact List.Nodup.map distinct (by decide : ([3,0,1,2] : List (Fin 4)).Nodup)
  obtain ⟨p, places⟩ := C6FiveVertexRelabel.extend_labels pairs axes targets
  let g := p.toEmbedding.trans f
  have g0 : g 0 = P.vertex 3 :=
    (congrArg f (places (0,position 3) (by simp [pairs]))).trans (located 3)
  have g1 : g 1 = P.vertex 0 :=
    (congrArg f (places (1,position 0) (by simp [pairs]))).trans (located 0)
  have g2 : g 2 = P.vertex 1 :=
    (congrArg f (places (2,position 1) (by simp [pairs]))).trans (located 1)
  have g3 : g 3 = P.vertex 2 :=
    (congrArg f (places (3,position 2) (by simp [pairs]))).trans (located 2)
  have cover : (graph block).support ⊆ Set.range g := by
    intro v hv
    obtain ⟨i, equal⟩ := inside hv
    exact ⟨p.symm i, by simpa [g] using equal⟩
  have sub := (graph_le_allSquares block).trans (allSquares_le G)
  have starts' : P.vertex (0 : Fin 4)=y := starts
  have ends' : P.vertex (3 : Fin 4)=x := ends
  have e0 : G.Adj (P.vertex (0 : Fin 4)) (P.vertex 1) := sub (P.step 0)
  have e1 : G.Adj (P.vertex (1 : Fin 4)) (P.vertex 2) := sub (P.step 1)
  have e2 : G.Adj (P.vertex (2 : Fin 4)) (P.vertex 3) := sub (P.step 2)
  have first : G.Adj (g 0) (g 1) := by simpa only [g0,g1,starts',ends'] using xy
  have second : G.Adj (g 1) (g 2) := by simpa only [g1,g2] using e0
  have third : G.Adj (g 2) (g 3) := by simpa only [g2,g3] using e1
  have fourth : G.Adj (g 3) (g 0) := by simpa only [g3,g0] using e2
  obtain ⟨K, maximal, e01, e12, e23, e30⟩ :=
    square_extension first second third fourth (g.injective.ne (by decide)) (g.injective.ne (by decide))
  let j : Biclique G := ⟨K, maximal⟩
  have member := C6BlockMaximality.mem_of_touches block j (fun i hi => by
    rcases touches_square block g cover i hi with in01 | in12 | in23 | in30
    · have restored : (graph block).Adj (g 0) (g 1) := iSup_adj.2 ⟨⟨i, hi⟩, in01⟩
      exact False.elim (absent (by simpa only [g0,g1,starts',ends'] using restored))
    · exact ⟨s(g 1,g 2), (mem_edgeSet K).2 e12, (mem_edgeSet i.val).2 in12⟩
    · exact ⟨s(g 2,g 3), (mem_edgeSet K).2 e23, (mem_edgeSet i.val).2 in23⟩
    · exact ⟨s(g 3,g 0), (mem_edgeSet K).2 e30, (mem_edgeSet i.val).2 in30⟩)
  have restored : (graph block).Adj (g 0) (g 1) := iSup_adj.2 ⟨⟨j, member⟩, e01⟩
  exact absent (by simpa only [g0,g1,starts',ends'] using restored)

/-- The actual five-vertex block supplies a local cut for the half-edge assembly. -/
theorem retain {V : Type u} [Fintype V] {G : SimpleGraph V} (block : Block G)
    [DecidableRel (graph block).Adj] (no6 : ¬ HasCycle G 6) (f : Fin 5 ↪ V)
    (inside : (graph block).support ⊆ Set.range f)
    (minimum : ∀ i, 3 ≤ ((graph block).comap f).degree i) :
    ∃ J : SimpleGraph V, J ≤ graph block ∧
      Nat.card (graph block).edgeSet ≤ 2 * Nat.card J.edgeSet ∧
      ∀ X : SimpleGraph V, X ≤ G → X ⊓ graph block ≤ J → AvoidsShortCyclesOn X (graph block) :=
  C6FiveVertexRelabel.retain_induced no6 ((graph_le_allSquares block).trans (allSquares_le G))
    (fun hx hy edge => induced block f inside minimum hx hy edge) f inside minimum

#check induced
#check retain
#print axioms induced
#print axioms retain

end Erdos556External.C6FiveVertexBlock
