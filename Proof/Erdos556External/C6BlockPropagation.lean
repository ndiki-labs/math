module
import all Erdos556External.C6SquareBlocks
import all Erdos556External.C6StrongInduction

/-! Christian Hissibini. Once a strongly induced graph contains one
constituent of a block, every other constituent stays in that graph.
Every other edge of a complete bipartite graph lies on a three-edge
alternate path between the endpoints of the shared edge. -/
namespace Erdos556External.C6BlockPropagation

open C6SquareBlocks C6MaximalBicliques C6StrongInduction
open SimpleGraph Erdos556.OddWindows Erdos556.IndexedPaths
set_option autoImplicit false
universe u

private theorem second_in_set {V : Type u} {s : Set V} (two : s.Nontrivial) (z : V) :
    ∃ w ∈ s, w ≠ z := by
  classical
  obtain ⟨x, hx, y, hy, xy⟩ := two
  by_cases same : x = z
  · exact ⟨y, hy, fun h => xy (same.trans h.symm)⟩
  · exact ⟨x, hx, same⟩

/-- A cyclic biclique sharing a single edge with a strongly induced
graph is entirely contained in it. -/
theorem biclique_le {V : Type u} {G H K : SimpleGraph V} (closed : StronglyInduced G H)
    (biclique : CyclicBiclique G K) {x y : V} (xyH : H.Adj x y) (xyK : K.Adj x y) :
    K ≤ H := by
  classical
  obtain ⟨sub,L,R,apart,twoLeft,twoRight,shape⟩ := biclique
  have forward {u v : V} (ul : u ∈ L) (vr : v ∈ R) : K.Adj u v :=
    (shape u v).2 (.inl ⟨ul,vr⟩)
  have different {u v : V} (ul : u ∈ L) (vr : v ∈ R) : u ≠ v :=
    fun equal => Set.disjoint_left.1 apart ul (equal.symm ▸ vr)
  have anchored {u v : V} (left : u ∈ L) (right : v ∈ R) (edge : H.Adj u v) :
      ∀ {a b : V}, a ∈ L → b ∈ R → H.Adj a b := by
    intro a b aLeft bRight
    obtain ⟨u', uLeft, differentU⟩ := second_in_set twoLeft u
    obtain ⟨v', vRight, differentV⟩ := second_in_set twoRight v
    have through (p q : V) (pLeft : p ∈ L) (qRight : q ∈ R) (pu : p ≠ u) (qv : q ≠ v) :
        H.Adj u q ∧ H.Adj q p ∧ H.Adj p v := by
      let walk : Path G.Adj 4 := ofList [u,q,p,v]
        ⟨by simp [List.nodup_cons, different left qRight, pu.symm, different left right,
          (different pLeft qRight).symm, qv, different pLeft right],
          .cons (sub (forward left qRight))
            (.cons (sub (forward pLeft qRight).symm) (.cons (sub (forward pLeft right)) (.single _)))⟩ rfl
      have all := closed 3 (by decide) walk edge.mem_support_left edge.symm.mem_support_left
      exact ⟨all 0, all 1, all 2⟩
    by_cases au : a = u
    · subst a
      by_cases bv : b = v
      · subst b
        exact edge
      exact (through u' b uLeft bRight differentU bv).1
    by_cases bv : b = v
    · subst b
      exact (through a v' aLeft vRight au differentV).2.2
    exact (through a b aLeft bRight au bv).2.1.symm
  have all {a b : V} (aLeft : a ∈ L) (bRight : b ∈ R) : H.Adj a b := by
    rcases (shape x y).1 xyK with ⟨hx,hy⟩ | ⟨hy,hx⟩
    · exact anchored hx hy xyH aLeft bRight
    · exact anchored hy hx xyH.symm aLeft bRight
  intro a b edge
  rcases (shape a b).1 edge with ⟨ha,hb⟩ | ⟨hb,ha⟩
  · exact all ha hb
  · exact (all hb ha).symm

/-- Containment of one constituent propagates to the entire maximal family. -/
theorem block_le {V : Type u} {G H : SimpleGraph V} (closed : StronglyInduced G H)
    (family : Block G) (seed : Biclique G) (member : seed ∈ family.val)
    (inside : seed.val ≤ H) : graph family ≤ H := by
  classical
  apply iSup_le
  intro other
  by_cases same : seed = other.val
  · rw [← same]
    exact inside
  obtain ⟨e,left,right⟩ := family.property.1.2 member other.property same
  revert left right
  refine Sym2.ind (fun x y => ?_) e
  intro left right
  exact biclique_le closed other.val.property.1 (inside ((mem_edgeSet seed.val).1 left)) ((mem_edgeSet other.val.val).1 right)

#check block_le
#print axioms block_le

end Erdos556External.C6BlockPropagation
