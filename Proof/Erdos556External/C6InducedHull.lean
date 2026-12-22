module
import all Erdos556External.C6FanStrongInduction
import all Erdos556External.C6BlockPropagation

/-! Christian Hissibini. A seed's exterior-segment obstruction applies
to the ambient induced graph on its support. This hull admits extra
ambient edges while preserving the exact vertex set. -/
namespace Erdos556External.C6InducedHull

open C6SquareBlocks C6FanStrongInduction C6StrongInduction SimpleGraph
set_option autoImplicit false
universe u

def hull {V : Type u} (G A : SimpleGraph V) : SimpleGraph V :=
  (G.induce A.support).map (Function.Embedding.subtype (· ∈ A.support))

theorem adj_iff {V : Type u} {G A : SimpleGraph V} {x y : V} :
    (hull G A).Adj x y ↔ x ∈ A.support ∧ y ∈ A.support ∧ G.Adj x y := by
  let f := Function.Embedding.subtype (· ∈ A.support)
  change ((G.induce A.support).map f).Adj x y ↔ _
  rw [map_adj]
  constructor
  · rintro ⟨⟨v,hv⟩,⟨w,hw⟩,edge,rfl,rfl⟩
    exact ⟨hv,hw,edge⟩
  · rintro ⟨hx,hy,edge⟩
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,edge,rfl,rfl⟩

theorem includes_seed {V : Type u} {G A : SimpleGraph V} (sub : A ≤ G) : A ≤ hull G A :=
  fun _ _ edge => adj_iff.2 ⟨edge.mem_support_left,edge.symm.mem_support_left,sub edge⟩

theorem support {V : Type u} {G A : SimpleGraph V} (sub : A ≤ G) : (hull G A).support = A.support := by
  ext x
  constructor
  · intro found
    obtain ⟨y,edge⟩ := (mem_support (hull G A)).1 found
    exact (adj_iff.1 edge).1
  · intro found
    obtain ⟨y,edge⟩ := (mem_support A).1 found
    exact (mem_support (hull G A)).2 ⟨y,includes_seed sub edge⟩

/-- The ambient hull of a seed with no exterior segment is strongly induced. -/
theorem closed {V : Type u} {G A : SimpleGraph V} (sub : A ≤ G)
    (outside : NoExternalSegment G A) : StronglyInduced G (hull G A) := by
  have exactSupport := support sub
  apply of_no_outside_segment
  · intro x y hx hy edge
    exact adj_iff.2 ⟨exactSupport ▸ hx,exactSupport ▸ hy,edge⟩
  · exact same_support exactSupport.symm outside

/-- A block seeded in the hull stays on the original support. -/
theorem block_support {V : Type u} {G A : SimpleGraph V} (sub : A ≤ G) (outside : NoExternalSegment G A)
    (family : Block G) (seed : Biclique G) (mem : seed ∈ family.val) (seedIn : seed.val ≤ A) :
    graph family ≤ hull G A ∧ (graph family).support ⊆ A.support := by
  have inHull := C6BlockPropagation.block_le (closed sub outside) family seed mem
    (seedIn.trans (includes_seed sub))
  refine ⟨inHull,?_⟩
  intro x present
  obtain ⟨y, edge⟩ := (mem_support (graph family)).1 present
  exact (adj_iff.1 (inHull edge)).1

#check block_support
#print axioms block_support

end Erdos556External.C6InducedHull
