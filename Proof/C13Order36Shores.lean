module
import all C13Order36Augment

/-! Christian Hissibini, private. Removing the possible common
vertex from the bipartition costs at most one vertex in total. -/
namespace Erdos556External.C13Order36Shores

open RamseyC9 C13TwelveVertexBlock C13Order36Augment
open C13BipartiteDefects (side member independent)
set_option autoImplicit false

theorem recruit (G : Graph 49) (B C : VertexSubset 49) (order : B.order=36)
    (dense : 323≤(G.induced B.vertex).edgeCount) (bipartite : (G.induced B.vertex).Bipartite)
    (overlap : (points C∩points B).card≤1) : Nonempty (Shores G B C) := by
  classical
  cases B with
  | mk n vertices distinct =>
    change n=36 at order
    subst n
    let B : VertexSubset 49 := ⟨36,vertices,distinct⟩
    change (points C∩points B).card≤1 at overlap
    let label : Fin 36 ↪ Fin 49 := ⟨vertices,distinct⟩
    obtain ⟨part,proper⟩ := bipartite
    obtain ⟨_,profile⟩ := C13Block36ExteriorBudget.profile (G.induced vertices) dense part proper
    let original (flag : Bool) := (side part flag).map label
    let clean (flag : Bool) := original flag\points C
    let lost (flag : Bool) := original flag∩points C
    have originalSub (flag : Bool) : original flag⊆points B := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
      exact onBlock B i
    have cleanSub (flag : Bool) : clean flag⊆points B\points C := fun x hx=>
      Finset.mem_sdiff.mpr ⟨originalSub flag (Finset.mem_sdiff.mp hx).1,(Finset.mem_sdiff.mp hx).2⟩
    have separate : Disjoint (original false) (original true) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨j,hj,eq⟩ := Finset.mem_map.mp hy
      have diff := (member part true j).mp hj
      rw [label.injective eq,(member part false i).mp hi] at diff
      cases diff
    have lostApart : Disjoint (lost false) (lost true) :=
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left separate
    have lostSub (flag : Bool) : lost flag⊆points C∩points B := fun x hx=>
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2,originalSub flag (Finset.mem_inter.mp hx).1⟩
    have losses := Finset.card_le_card (Finset.union_subset (lostSub false) (lostSub true))
    rw [Finset.card_union_of_disjoint lostApart] at losses
    have count (flag : Bool) : (lost flag).card+(clean flag).card=(side part flag).card := by
      exact (Finset.card_inter_add_card_sdiff (original flag) (points C)).trans (Finset.card_map label)
    have balanced : 16≤(clean false).card ∧ 16≤(clean true).card ∧ 35≤(clean false).card+(clean true).card := by
      have p := count false
      have q := count true
      omega
    have stable (flag : Bool) (x : Fin 49) (hx : x∈clean flag) (y : Fin 49) (hy : y∈clean flag) : ¬G.Adj x y := by
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp (Finset.mem_sdiff.mp hx).1
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp (Finset.mem_sdiff.mp hy).1
      exact independent (G.induced vertices) part proper flag i hi j hj
    have cleanApart : Disjoint (clean false) (clean true) :=
      Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset separate
    by_cases atLeast : 18≤(clean true).card
    · exact ⟨⟨clean false,clean true,cleanSub false,cleanSub true,cleanApart,stable false,stable true,
         balanced.1,atLeast,fun low=>by have := balanced.2.2;omega⟩⟩
    exact ⟨⟨clean true,clean false,cleanSub true,cleanSub false,cleanApart.symm,stable true,stable false,
      balanced.2.1,by have := balanced.2.2;omega,fun low=>by have := balanced.2.2;omega⟩⟩

#print axioms recruit
end Erdos556External.C13Order36Shores
