module
import all C13ContractionCycle
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-! Christian Hissibini, private. The contraction loss used in the
odd-circumference stability argument, §4.2. -/
namespace Erdos556External.C13ContractibleEdge

open SimpleGraph
set_option autoImplicit false

private theorem edges_delete_add_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    (G.induce ({x}ᶜ : Set V)).edgeFinset.card+G.degree x=G.edgeFinset.card := by
  rw [G.card_edgeFinset_induce_compl_singleton, G.card_edgeFinset_deleteIncidenceSet]
  exact Nat.sub_add_cancel (G.degree_le_card_edgeFinset x)

theorem edge_loss {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V)
    (y : ↥({x}ᶜ : Set V)) (edge : G.Adj x y.val) :
    (contracted G x y).edgeSet.ncard + 1 + ({v : V | G.Adj x v ∧ G.Adj y.val v} : Set V).ncard =
      G.edgeSet.ncard := by
  classical
  let U := ↥({x}ᶜ : Set V)
  let K := G.induce ({x}ᶜ : Set V)
  let H := contracted G x y
  let X : Finset U := Finset.univ.filter (fun v=>G.Adj x v.val ∧ v≠y)
  let Y := K.neighborFinset y
  let labels : U ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have sameDelete : H.induce ({y}ᶜ : Set U)=K.induce ({y}ᶜ : Set U) := by
    ext a b
    constructor
    · rintro ⟨_,h|⟨same,_⟩|⟨same,_⟩⟩
      · exact h
      · exact (a.property same).elim
      exact (b.property same).elim
    intro adj
    exact ⟨fun eq=>G.irrefl (congrArg (fun v : U=>v.val) eq ▸ (show G.Adj a.val.val b.val.val from adj)),
      Or.inl adj⟩
  have old := edges_delete_add_degree K y
  have folded := edges_delete_add_degree H y
  have sameCard : (H.induce ({y}ᶜ : Set U)).edgeFinset.card=
      (K.induce ({y}ᶜ : Set U)).edgeFinset.card := by
    change (H.induce ({y}ᶜ : Set U)).edgeSet.toFinset.card=
      (K.induce ({y}ᶜ : Set U)).edgeSet.toFinset.card
    rw [← Set.ncard_eq_toFinset_card',← Set.ncard_eq_toFinset_card',sameDelete]
  rw [sameCard] at folded
  have newNeighbours : H.neighborFinset y=Y∪X := by
    ext v
    rw [mem_neighborFinset,Finset.mem_union]
    change _↔v∈K.neighborFinset y ∨ v∈X
    rw [mem_neighborFinset,Finset.mem_filter]
    simp only [Finset.mem_univ,true_and]
    constructor
    · rintro ⟨ne,h|⟨_,h⟩|⟨same,_⟩⟩
      · exact Or.inl h
      · exact Or.inr ⟨h,ne.symm⟩
      exact (ne same.symm).elim
    rintro (h|⟨h,ne⟩)
    · have actual : G.Adj y.val v.val := h
      exact ⟨fun eq=>G.irrefl (congrArg Subtype.val eq ▸ actual),Or.inl h⟩
    exact ⟨ne.symm,Or.inr (Or.inl ⟨rfl,h⟩)⟩
  have xNeighbours : X.map labels=(G.neighborFinset x).erase y.val := by
    ext v
    simp only [Finset.mem_map,Finset.mem_erase,X,Finset.mem_filter,Finset.mem_univ,
      true_and,mem_neighborFinset]
    constructor
    · rintro ⟨w,⟨adj,ne⟩,same⟩
      change w.val=v at same
      subst v
      exact ⟨fun eq=>ne (Subtype.ext eq),adj⟩
    rintro ⟨ne,adj⟩
    exact ⟨⟨v,adj.ne.symm⟩,⟨adj,fun eq=>ne (congrArg Subtype.val eq)⟩,rfl⟩
  have common : (Y∩X).map labels=({v : V | G.Adj x v ∧ G.Adj y.val v} : Set V).toFinset := by
    ext v
    simp only [Finset.mem_map,Finset.mem_inter,X,Finset.mem_filter,Finset.mem_univ,
      true_and,Set.mem_toFinset,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w,⟨mem,adj,_⟩,same⟩
      change w.val=v at same
      subst v
      exact ⟨adj,(K.mem_neighborFinset y w).mp mem⟩
    rintro ⟨adj,next⟩
    let w : U := ⟨v,adj.ne.symm⟩
    exact ⟨w,⟨(K.mem_neighborFinset y w).mpr next,adj,
      fun eq=>next.ne (congrArg Subtype.val eq).symm⟩,rfl⟩
  have fourth := congrArg Finset.card common
  rw [Finset.card_map, ← Set.ncard_eq_toFinset_card'] at fourth
  have third := congrArg Finset.card xNeighbours
  rw [Finset.card_map,Finset.card_erase_of_mem ((G.mem_neighborFinset x y.val).mpr edge),
    G.card_neighborFinset_eq_degree] at third
  have positive : 1≤G.degree x := by
    rw [←G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨y.val,(G.mem_neighborFinset x y.val).mpr edge⟩
  have first := edges_delete_add_degree G x
  have union := Finset.card_union_add_card_inter Y X
  rw [← newNeighbours, H.card_neighborFinset_eq_degree] at union
  have oldSize : Y.card=K.degree y := K.card_neighborFinset_eq_degree y
  change _ + _ + _ = _
  have foldCard : H.edgeFinset.card=(contracted G x y).edgeSet.ncard := (Set.ncard_eq_toFinset_card' _).symm
  have sourceCard : G.edgeFinset.card=G.edgeSet.ncard := (Set.ncard_eq_toFinset_card' _).symm
  change K.edgeFinset.card+G.degree x=G.edgeFinset.card at first
  omega

/-- The edge budget and the cycle ceiling for a BP2 contraction at the
orders relevant to k=13. The admissibility of the selected edge is explicit. -/
theorem bp2_budget {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V)
    (y : ↥({x}ᶜ : Set V)) (edge : G.Adj x y.val)
    (few : ({v : V | G.Adj x v ∧ G.Adj y.val v} : Set V).ncard≤4)
    (order : 16≤Fintype.card V)
    (dense : 5*Fintype.card V-12<G.edgeSet.ncard)
    (ceiling : ∀ {z : V} (C : G.Walk z z),C.IsCycle → C.length<13) :
    5*(Fintype.card V-1)-12<(contracted G x y).edgeSet.ncard ∧
      15+3*(Fintype.card V-1)<(contracted G x y).edgeSet.ncard ∧
      ∀ {z : ↥({x}ᶜ : Set V)} (C : (contracted G x y).Walk z z),C.IsCycle → C.length<13 := by
  have loss := edge_loss G x y edge
  have newDense : 5*(Fintype.card V-1)-12<(contracted G x y).edgeSet.ncard := by omega
  exact ⟨newDense,by omega,preserves_cycle_ceiling G x y edge 13 ceiling⟩

/-- Low degree guarantees an admissible edge for the preceding step. -/
theorem admissible_of_low_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    (order : 16≤Fintype.card V)
    (deletion : ∀ z,(G.induce ({z}ᶜ : Set V)).Connected) (x : V)
    (degree : (G.neighborSet x).ncard≤5) :
    ∃ y : ↥({x}ᶜ : Set V),G.Adj x y.val ∧
      ({v : V | G.Adj x v ∧ G.Adj y.val v} : Set V).ncard≤4 ∧
      ∀ z : ↥({x}ᶜ : Set V),
        ((contracted G x y).induce ({z}ᶜ : Set ↥({x}ᶜ : Set V))).Connected := by
  classical
  obtain ⟨y,edge,connected⟩ := exists_preserving_contraction G (by omega) deletion x
  refine ⟨y,edge,?_,connected⟩
  let common := ({v : V | G.Adj x v ∧ G.Adj y.val v} : Set V)
  have below : insert y.val common ⊆ G.neighborSet x := by
    rintro v (eq|⟨first,_⟩)
    · exact eq.symm ▸ edge
    exact first
  have fresh : y.val∉common := fun h=>G.irrefl h.2
  have upper := Set.ncard_le_ncard below
  rw [Set.ncard_insert_of_notMem fresh] at upper
  change common.ncard≤4
  omega

#check bp2_budget
#check admissible_of_low_degree
#print axioms bp2_budget
#print axioms admissible_of_low_degree

end Erdos556External.C13ContractibleEdge
