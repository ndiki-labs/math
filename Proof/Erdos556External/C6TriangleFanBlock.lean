module
import all Erdos556External.C6FanStrongInduction
import all Erdos556External.C6FanBicliques

/-! Christian Hissibini. A triangle-fan block is induced on its support.
A missing ambient edge forms a square meeting both constituent fans,
which forces its maximal biclique into the actual block. -/
namespace Erdos556External.C6TriangleFanBlock

open C6SquareBlocks C6MaximalBicliques C6IsolatedBlockEdges C6ShortCyclePaths
open C6FanEdgePaths C6StrongInduction C6BlockDisjointnessAdjacent SimpleGraph
set_option autoImplicit false
universe u

/-- Any ambient square meeting every constituent is absorbed by the block. -/
theorem absorb_square {V : Type u} [Finite V] {G : SimpleGraph V} (family : Block G)
    {v w x y : V} (vw : G.Adj v w) (wx : G.Adj w x) (xy : G.Adj x y) (yv : G.Adj y v)
    (vx : v ≠ x) (wy : w ≠ y)
    (touches : ∀ i ∈ family.val,
      i.val.Adj v w ∨ i.val.Adj w x ∨ i.val.Adj x y ∨ i.val.Adj y v) :
    (graph family).Adj v w := by
  obtain ⟨K,maximal,k₀,k₁,k₂,k₃⟩ := square_extension vw wx xy yv vx wy
  let j : Biclique G := ⟨K,maximal⟩
  have member := C6BlockMaximality.mem_of_touches family j (fun i h => by
    rcases touches i h with e | e | e | e
    · exact ⟨s(v,w),(mem_edgeSet K).2 k₀, (mem_edgeSet i.val).2 e⟩
    · exact ⟨s(w,x),(mem_edgeSet K).2 k₁, (mem_edgeSet i.val).2 e⟩
    · exact ⟨s(x,y),(mem_edgeSet K).2 k₂, (mem_edgeSet i.val).2 e⟩
    · exact ⟨s(y,v),(mem_edgeSet K).2 k₃, (mem_edgeSet i.val).2 e⟩)
  exact iSup_adj.2 ⟨⟨j,member⟩,k₀⟩

theorem support_cases {V : Type u} {B : SimpleGraph V} (H : Fans B)
    {v : V} (hv : v ∈ B.support) : v ∈ H.core ∨ v ∈ H.leaves := by
  obtain ⟨w,edge⟩ := (mem_support B).1 hv
  rcases H.cases_adj edge with ⟨first,_⟩ | ⟨l,rfl,_⟩ | ⟨l,_,rfl | rfl⟩
  · exact .inl first
  · exact .inr l.property
  · exact .inl H.hub_mem
  · exact .inl (H.other_mem l)

private theorem core_leaf_ne {V : Type u} {B : SimpleGraph V} (H : Fans B)
    {v : V} (h : v ∈ H.core) (l : H.leaves) : v ≠ l.val :=
  fun eq => Set.disjoint_left.1 H.separate h (eq.symm ▸ l.property)

theorem induced {V : Type u} [Finite V] {G : SimpleGraph V} (family : Block G) (H : Fans (graph family))
    {a b : V} (ha : a ∈ H.core) (hb : b ∈ H.core)
    (onlyCore : ∀ v ∈ H.core, v = H.hub ∨ v = a ∨ v = b)
    (anchors : ∀ l, H.other l = a ∨ H.other l = b)
    {x y : V} (hx : x ∈ (graph family).support) (hy : y ∈ (graph family).support) (xy : G.Adj x y) :
    (graph family).Adj x y := by
  classical
  have sub := (graph_le_allSquares family).trans (allSquares_le G)
  have coreEdge {v w : V} (hv : v ∈ H.core) (hw : w ∈ H.core) (ne : v ≠ w) : G.Adj v w :=
    sub (H.central hv hw ne)
  have leafCore (l : H.leaves) {v : V} (hv : v ∈ H.core) (edge : G.Adj l.val v) :
      (graph family).Adj l.val v := by
    let z := H.other l
    by_cases hub : v = H.hub
    · subst v
      exact (H.at_hub l).symm
    by_cases sec : v = z
    · subst v
      exact (H.at_other l).symm
    have hz : z ∈ H.core := H.other_mem l
    have zHub : z ≠ H.hub := H.other_ne l
    have pair (t : V) (fromSide : t = a ∨ t = b) : t = v ∨ t = z := by
      have vSide := (onlyCore v hv).resolve_left hub
      have zSide : z = a ∨ z = b := anchors l
      rcases fromSide with rfl | rfl <;> rcases vSide with ev | ev <;> rcases zSide with ez | ez
      all_goals first
        | exact .inl ev.symm
        | exact .inr ez.symm
        | exact (sec (ev.trans ez.symm)).elim
    have centreEdge := coreEdge hv hz sec
    have toHub := coreEdge hz H.hub_mem zHub
    have enters := sub (H.at_hub l)
    apply absorb_square family edge centreEdge toHub enters (core_leaf_ne H hz l).symm hub
    intro i member
    have touches {t : V} (shape : i.val = full G H.hub t) (whereAt : t = a ∨ t = b) :
        i.val.Adj v z := by
      rw [shape]
      apply full_adj.2
      rcases pair t whereAt with rfl | rfl
      · exact .inl ⟨.inr rfl,toHub.symm,centreEdge⟩
      · exact .inr ⟨.inr rfl,coreEdge H.hub_mem hv (Ne.symm (show v ≠ H.hub from hub)),centreEdge.symm⟩
    rcases C6FanBicliques.triangle_constituents family H onlyCore anchors i member with left | right
    · exact .inr (.inl (touches left (.inl rfl)))
    · exact .inr (.inl (touches right (.inr rfl)))
  rcases support_cases H hx with xCore | xLeaf <;> rcases support_cases H hy with yCore | yLeaf
  · exact H.central xCore yCore xy.ne
  · exact (leafCore ⟨y,yLeaf⟩ xCore xy.symm).symm
  · exact leafCore ⟨x,xLeaf⟩ yCore xy
  let l : H.leaves := ⟨x,xLeaf⟩
  let r : H.leaves := ⟨y,yLeaf⟩
  let z := H.other l
  have hz : z ∈ H.core := H.other_mem l
  have xHub : G.Adj H.hub x := sub (H.at_hub l)
  have xOther : G.Adj z x := sub (H.at_other l)
  have yHub : G.Adj H.hub y := sub (H.at_hub r)
  have centreEdge : G.Adj H.hub z := coreEdge H.hub_mem hz (H.other_ne l).symm
  apply absorb_square family xy yHub.symm centreEdge xOther
    (core_leaf_ne H H.hub_mem l).symm (core_leaf_ne H hz r).symm
  intro i member
  have touches {t : V} (ht : t ∈ H.core) (shape : i.val = full G H.hub t) :
      i.val.Adj H.hub z ∨ i.val.Adj z x := by
    rw [shape]
    by_cases coincident : t = z
    · subst t
      exact .inr (full_adj.2 (.inl ⟨.inr rfl,xHub,xOther⟩))
    · exact .inl (full_adj.2 (.inl ⟨.inl rfl,centreEdge,coreEdge ht hz coincident⟩))
  rcases C6FanBicliques.triangle_constituents family H onlyCore anchors i member with left | right
  · exact .inr (.inr (touches ha left))
  · exact .inr (.inr (touches hb right))

/-- A block with the triangle-fan shape supplies the local geometry and cut. -/
theorem retain {V : Type u} [Fintype V] {G : SimpleGraph V} (family : Block G) (H : Fans (graph family))
    (no6 : ¬ HasCycle G 6) {a b : V} (ha : a ∈ H.core) (hb : b ∈ H.core) (ab : a ≠ b)
    (onlyCore : ∀ v ∈ H.core, v = H.hub ∨ v = a ∨ v = b)
    (anchors : ∀ l, H.other l = a ∨ H.other l = b)
    (leftExists : ∃ l, H.other l = a) (rightExists : ∃ l, H.other l = b) :
    (StronglyInduced G (graph family) ∧ AdjacentThroughThird (graph family)) ∧
    ∃ J : SimpleGraph V, J ≤ graph family ∧ Nat.card (graph family).edgeSet ≤ 2 * Nat.card J.edgeSet ∧
      ∀ X : SimpleGraph V, X ≤ G → X ⊓ graph family ≤ J →
        AvoidsShortCyclesOn X (graph family) := by
  classical
  have common {z : V} (hasLeaf : ∃ l, H.other l = z) (w : V)
      (first : G.Adj H.hub w) (second : G.Adj z w) : w ∈ (graph family).support := by
    obtain ⟨l,equal⟩ := hasLeaf
    exact C6FanBicliques.common_neighbours family H l first (equal.symm ▸ second)
  have sub := (graph_le_allSquares family).trans (allSquares_le G)
  have closed := C6FanStrongInduction.triangle H no6 sub
    (fun hx hy edge => induced family H ha hb onlyCore anchors hx hy edge)
    ha hb ab onlyCore anchors leftExists rightExists (common leftExists) (common rightExists)
  have hubDifferent {z : V} (hasLeaf : ∃ l, H.other l = z) : H.hub ≠ z := by
    obtain ⟨l,equal⟩ := hasLeaf
    exact fun h => H.other_ne l (equal.trans h.symm)
  have exactCore : H.core.toFinset = ({H.hub,a,b} : Finset V) := by
    ext v
    simp only [Set.mem_toFinset,Finset.mem_insert,Finset.mem_singleton]
    refine ⟨onlyCore v,?_⟩
    rintro (rfl | rfl | rfl)
    · exact H.hub_mem
    · exact ha
    · exact hb
  have count : Nat.card H.core = 3 := by
    have size : H.core.toFinset.card = 3 := by
      rw [exactCore]
      simp [hubDifferent leftExists,hubDifferent rightExists,ab]
    simpa only [Set.toFinset_card,Nat.card_eq_fintype_card] using size
  exact ⟨⟨closed,C6FanEdgePaths.through_third H⟩,C6FanEdgePaths.retain H (.inl count) closed⟩

#check induced
#check retain
#print axioms induced
#print axioms retain

end Erdos556External.C6TriangleFanBlock
