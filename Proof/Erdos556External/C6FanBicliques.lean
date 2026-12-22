module
public meta import Lean.PrivateName
import all Erdos556External.C6FanEdgePaths
import Lean

/-! Christian Hissibini. A constituent biclique using a leaf must
use its two actual anchors as the opposite side. Maximality then
recruits their full common neighbourhood. -/
namespace Erdos556External.C6FanBicliques

open C6FanEdgePaths C6SquareBlocks C6MaximalBicliques C6IsolatedBlockEdges SimpleGraph
set_option autoImplicit false
universe u

macro "bicliqueFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.C6MaximalBicliques name.getId))

private theorem adjacent_to_leaf {V : Type u} {B : SimpleGraph V} (H : Fans B) (l : H.leaves)
    {z : V} (edge : B.Adj l.val z) : z = H.hub ∨ z = H.other l := by
  rcases H.cases_adj edge with ⟨core,_⟩ | ⟨k,same,target⟩ | ⟨k,_,atCore⟩
  · exact (Set.disjoint_left.1 H.separate core l.property).elim
  · have equal : k = l := Subtype.ext same.symm
    simpa only [equal] using target
  · have core : l.val ∈ H.core := by
      rcases atCore with equal | equal
      · exact equal.symm ▸ H.hub_mem
      · exact equal.symm ▸ H.other_mem k
    exact (Set.disjoint_left.1 H.separate core l.property).elim

private theorem pair_in_set {V : Type u} {s : Set V} {a b : V} (two : s.Nontrivial)
    (covers : ∀ v ∈ s, v = a ∨ v = b) : a ∈ s ∧ b ∈ s := by
  obtain ⟨x,hx,y,hy,different⟩ := two
  rcases covers x hx with rfl | rfl <;> rcases covers y hy with rfl | rfl
  · exact (different rfl).elim
  · exact ⟨hx,hy⟩
  · exact ⟨hy,hx⟩
  · exact (different rfl).elim

/-- A constituent using a leaf is one of the complete bipartite fans. -/
theorem leaf_forces_anchors {V : Type u} {G : SimpleGraph V} (family : Block G)
    (H : Fans (graph family)) (i : Biclique G) (member : i ∈ family.val)
    (l : H.leaves) (uses : l.val ∈ i.val.support) :
    i.val = full G H.hub (H.other l) := by
  have inFamily : i.val ≤ graph family := le_iSup (fun j : ↥family.val => j.val.val) ⟨i,member⟩
  obtain ⟨_,L,R,_,twoL,twoR,shape⟩ := i.property.1
  have normalized {A D : Set V}
      (read : ∀ x y, i.val.Adj x y ↔ (x ∈ A ∧ y ∈ D) ∨ (y ∈ A ∧ x ∈ D))
      (twoA : A.Nontrivial) (twoD : D.Nontrivial) (leafIn : l.val ∈ D) :
      i.val = full G H.hub (H.other l) := by
    have covers (z : V) (hz : z ∈ A) : z = H.hub ∨ z = H.other l :=
      adjacent_to_leaf H l (inFamily ((read l.val z).2 (.inr ⟨hz,leafIn⟩)))
    obtain ⟨hub,other⟩ := pair_in_set twoA covers
    exact ((bicliqueFact% Erdos556External.C6MaximalBicliques.from_two_anchors)
      i.property read hub other (H.other_ne l).symm twoD covers).1
  obtain ⟨z,edge⟩ := (mem_support i.val).1 uses
  rcases (shape l.val z).1 edge with ⟨onLeft,_⟩ | ⟨_,onRight⟩
  · have reversed (x y : V) : i.val.Adj x y ↔ (x ∈ R ∧ y ∈ L) ∨ (y ∈ R ∧ x ∈ L) := by
      refine (shape x y).trans ?_
      constructor <;> rintro (⟨first,second⟩ | ⟨first,second⟩)
      · exact .inr ⟨second,first⟩
      · exact .inl ⟨second,first⟩
      · exact .inr ⟨second,first⟩
      · exact .inl ⟨second,first⟩
    exact normalized reversed twoR twoL onLeft
  · exact normalized shape twoL twoR onRight

/-- The two possibilities for a constituent relative to the core and the leaves. -/
theorem member_cases {V : Type u} {G : SimpleGraph V} (family : Block G)
    (H : Fans (graph family)) (i : Biclique G) (member : i ∈ family.val) :
    i.val.support ⊆ H.core ∨ ∃ l : H.leaves, i.val = full G H.hub (H.other l) := by
  classical
  by_cases leaf : ∃ l : H.leaves, l.val ∈ i.val.support
  · obtain ⟨l,used⟩ := leaf
    exact .inr ⟨l,leaf_forces_anchors family H i member l used⟩
  refine .inl ?_
  intro v supported
  obtain ⟨w,edge⟩ := (mem_support i.val).1 supported
  have inFamily : (graph family).Adj v w := iSup_adj.2 ⟨⟨i,member⟩,edge⟩
  rcases H.cases_adj inFamily with ⟨core,_⟩ | ⟨l,rfl,_⟩ | ⟨l,_,rfl | rfl⟩
  · exact core
  · exact (leaf ⟨l,supported⟩).elim
  · exact H.hub_mem
  · exact H.other_mem l

private theorem at_least_four {V : Type u} {G K : SimpleGraph V}
    (biclique : CyclicBiclique G K) : ∃ a b c d : V, [a,b,c,d].Nodup ∧
      a ∈ K.support ∧ b ∈ K.support ∧ c ∈ K.support ∧ d ∈ K.support := by
  obtain ⟨_,L,R,disjoint,twoL,twoR,shape⟩ := biclique
  obtain ⟨a,ha,b,hb,ab⟩ := twoL
  obtain ⟨c,hc,d,hd,cd⟩ := twoR
  have apart {v w : V} (hv : v ∈ L) (hw : w ∈ R) : v ≠ w :=
    fun eq => Set.disjoint_left.1 disjoint hv (eq.symm ▸ hw)
  have ac : K.Adj a c := (shape a c).2 (.inl ⟨ha,hc⟩)
  have bc : K.Adj b c := (shape b c).2 (.inl ⟨hb,hc⟩)
  have ad : K.Adj a d := (shape a d).2 (.inl ⟨ha,hd⟩)
  exact ⟨a,b,c,d,by simp [List.nodup_cons,ab,cd,apart ha hc,apart ha hd,apart hb hc,apart hb hd],
    ac.mem_support_left,bc.mem_support_left,ac.symm.mem_support_left,ad.symm.mem_support_left⟩

/-- In the triangle case every constituent is one of the two fans. -/
theorem triangle_constituents {V : Type u} {G : SimpleGraph V} (family : Block G)
    (H : Fans (graph family)) {a b : V}
    (core : ∀ x ∈ H.core, x = H.hub ∨ x = a ∨ x = b)
    (anchors : ∀ l, H.other l = a ∨ H.other l = b)
    (i : Biclique G) (member : i ∈ family.val) :
    i.val = full G H.hub a ∨ i.val = full G H.hub b := by
  classical
  rcases member_cases family H i member with within | ⟨l,shape⟩
  · obtain ⟨w,x,y,z,distinct,hw,hx,hy,hz⟩ := at_least_four i.property.1
    have included : ([w,x,y,z] : List V).toFinset ⊆ ({H.hub,a,b} : Finset V) := by
      intro v hv
      have hs : v ∈ i.val.support := by
        have located := List.mem_toFinset.1 hv
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at located
        rcases located with rfl | rfl | rfl | rfl
        · exact hw
        · exact hx
        · exact hy
        · exact hz
      simpa only [Finset.mem_insert,Finset.mem_singleton] using core v (within hs)
    have upper : ({H.hub,a,b} : Finset V).card ≤ 3 := by
      have first := Finset.card_insert_le (s := ({a,b} : Finset V)) (a := H.hub)
      have second := Finset.card_insert_le (s := ({b} : Finset V)) (a := a)
      simp only [Finset.card_singleton] at second
      omega
    have lower := Finset.card_le_card included
    rw [List.toFinset_card_of_nodup distinct] at lower
    change 4 ≤ ({H.hub,a,b} : Finset V).card at lower
    exact False.elim (by omega)
  · rcases anchors l with aAt | bAt
    · exact .inl (shape.trans (congrArg (full G H.hub) aAt))
    · exact .inr (shape.trans (congrArg (full G H.hub) bAt))

/-- Once a leaf of a given fan is present, all ambient common
neighbours of its two anchors are in the support of the block. -/
theorem common_neighbours {V : Type u} {G : SimpleGraph V} (family : Block G)
    (H : Fans (graph family)) (l : H.leaves) {z : V}
    (first : G.Adj H.hub z) (other : G.Adj (H.other l) z) : z ∈ (graph family).support := by
  obtain ⟨i,edge⟩ := iSup_adj.1 (H.at_hub l)
  have represented := leaf_forces_anchors family H i.val i.property l edge.symm.mem_support_left
  have actual : (full G H.hub (H.other l)).Adj H.hub z :=
    full_adj.2 (.inl ⟨.inl rfl,first,other⟩)
  have present : (graph family).Adj H.hub z := iSup_adj.2 ⟨i,represented.symm ▸ actual⟩
  exact present.symm.mem_support_left

#check leaf_forces_anchors
#check triangle_constituents
#check common_neighbours
#print axioms leaf_forces_anchors
#print axioms triangle_constituents
#print axioms common_neighbours

end Erdos556External.C6FanBicliques
