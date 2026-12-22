module
import all C13UniversalForestSelect

/-! Christian Hissibini, private. Five universal vertices leave eight
vertices. Seven low-degree vertices have at most one neighbour on
that side. An edge between two of them can be completed to the full rim. -/
namespace Erdos556External.C13UniversalTerminal

open SimpleGraph C13Terminal13Shape C13UniversalForestSelect
open scoped Classical
set_option autoImplicit false

private theorem split_count {V : Type} [Fintype V] (G : SimpleGraph V) :
    G.edgeSet.ncard+Gᶜ.edgeSet.ncard=Nat.choose (Fintype.card V) 2 := by
  classical
  have all := Finset.card_union_add_card_inter G.edgeFinset Gᶜ.edgeFinset
  rw [←edgeFinset_sup,←edgeFinset_inf] at all
  simp only [←Set.ncard_coe_finset,coe_edgeFinset,sup_compl_eq_top,inf_compl_eq_bot] at all
  have topCard : (⊤ : SimpleGraph V).edgeSet.ncard=Nat.choose (Fintype.card V) 2 := by
    rw [←coe_edgeFinset,Set.ncard_coe_finset,card_edgeFinset_top_eq_card_choose_two]
  have empty : (⊥ : SimpleGraph V).edgeSet.ncard=0 := by simp
  omega

theorem structure_or_cycle {V : Type} [Fintype V] (G : SimpleGraph V) (order : Fintype.card V=13)
    (dense : 53<G.edgeSet.ncard)
    (manyLow : 7≤((Finset.univ : Finset V).filter (fun v=>G.degree v≤6)).card)
    (A : Finset V) (five : A.card=5) (full : ∀ v∈A,Universal G v) :
    (∃ I : Finset V,I.card=7 ∧ ∀ u∈I,∀ v∈I,¬G.Adj u v) ∨ Rim G := by
  classical
  let B := (Finset.univ : Finset V) \ A
  let W := ↥B
  let H : SimpleGraph W := G.induce (B : Set V)
  let low := (Finset.univ : Finset V).filter (fun v=>G.degree v≤6)
  have bCard : B.card=8 := by
    unfold B
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,order,five]
  have wCard : Fintype.card W=8 := by rw [Fintype.card_coe,bCard]
  have degrees (v : V) (member : v∈A) : G.degree v=12 := by
    have exact : G.neighborFinset v=Finset.univ.erase v := by
      ext w
      simp only [mem_neighborFinset,Finset.mem_erase,Finset.mem_univ,and_true]
      exact ⟨fun edge=>edge.ne.symm,fun ne=>full v member w ne.symm⟩
    rw [←G.card_neighborFinset_eq_degree,exact,Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,order]
  have lowInB : low⊆B := by
    intro v member
    have cap : G.degree v≤6 := (Finset.mem_filter.mp member).2
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun atA=>by have n:=degrees v atA;omega⟩
  by_cases stable : ∀ x∈low,∀ y∈low,¬G.Adj x y
  · obtain ⟨I,inLow,seven⟩ := Finset.exists_subset_card_eq manyLow
    exact Or.inl ⟨I,seven,fun u hu v hv=>stable u (inLow hu) v (inLow hv)⟩
  push Not at stable
  obtain ⟨u,lowU,v,lowV,uv⟩ := stable
  let x : W := ⟨u,lowInB lowU⟩
  let y : W := ⟨v,lowInB lowV⟩
  have xy : H.Adj x y := uv
  let source := (finCongr (show Fintype.card ↥A=5 by rw [Fintype.card_coe,five])).symm.trans (Fintype.equivFin ↥A).symm
  let label : Fin 5 ↪ V := ⟨Subtype.val ∘ source,Subtype.val_injective.comp source.injective⟩
  let out : W ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have separated (i : Fin 5) (w : W) : label i≠out w :=
    fun eq=>by
      change (source i).val=w.val at eq
      exact (Finset.mem_sdiff.mp w.property).2 (eq ▸ (source i).property)
  have low_one (w : W) (bound : G.degree w.val≤6) (p q : W) (wp : H.Adj w p) (wq : H.Adj w q) : p=q := by
    by_contra ne
    have pFree : p.val∉A := (Finset.mem_sdiff.mp p.property).2
    have qFree : q.val∉A := (Finset.mem_sdiff.mp q.property).2
    have pDiff : p.val≠q.val := fun same=>ne (Subtype.ext same)
    have qNew : q.val∉insert p.val A := fun mem=>(Finset.mem_insert.mp mem).elim pDiff.symm qFree
    have included : insert q.val (insert p.val A)⊆G.neighborFinset w.val := by
      intro z mem
      apply (G.mem_neighborFinset _ _).mpr
      rcases Finset.mem_insert.mp mem with rfl|later
      · exact wq
      rcases Finset.mem_insert.mp later with rfl|inA
      · exact wp
      exact (full z inA w.val (fun eq=>(Finset.mem_sdiff.mp w.property).2 (eq ▸ inA))).symm
    have count := Finset.card_le_card included
    rw [Finset.card_insert_of_notMem qNew,Finset.card_insert_of_notMem pFree,five,G.card_neighborFinset_eq_degree] at count
    omega
  have uDegree : G.degree x.val≤6 := (Finset.mem_filter.mp lowU).2
  have vDegree : G.degree y.val≤6 := (Finset.mem_filter.mp lowV).2
  have discrete (r s : W) (edge : H.Adj r s) (other : s(r,s)≠s(x,y)) :
      r≠x ∧ r≠y ∧ s≠x ∧ s≠y := by
    refine ⟨?_,?_,?_,?_⟩
    · intro rx
      subst r
      have eq := low_one x uDegree s y edge xy
      exact other (Sym2.eq_iff.mpr (Or.inl ⟨rfl,eq⟩))
    · intro ry
      subst r
      have eq := low_one y vDegree s x edge xy.symm
      exact other (Sym2.eq_iff.mpr (Or.inr ⟨rfl,eq⟩))
    · intro sx
      subst s
      have eq := low_one x uDegree r y edge.symm xy
      exact other (Sym2.eq_iff.mpr (Or.inr ⟨eq,rfl⟩))
    intro sy
    subst s
    have eq := low_one y vDegree r x edge.symm xy.symm
    exact other (Sym2.eq_iff.mpr (Or.inl ⟨eq,rfl⟩))
  let carry : Hᶜ ↪g Gᶜ := ⟨out,by
    intro x y
    change (x.val≠y.val ∧ ¬G.Adj x.val y.val) ↔ (x≠y ∧ ¬H.Adj x y)
    simp only [ne_eq,Subtype.val_inj]
    rfl⟩
  have fewer : Hᶜ.edgeSet.ncard≤Gᶜ.edgeSet.ncard :=
    Nat.card_le_card_of_injective _ carry.mapEdgeSet.injective
  have allG := split_count G
  have allH := split_count H
  rw [order,show Nat.choose 13 2=78 by decide] at allG
  have wNat : Nat.card W=8 := Nat.card_eq_fintype_card.trans wCard
  simp only [←Nat.card_eq_fintype_card] at allH
  change H.edgeSet.ncard+Hᶜ.edgeSet.ncard=Nat.choose (Nat.card W) 2 at allH
  rw [wNat,show Nat.choose 8 2=28 by decide] at allH
  have stock : 3≤H.edgeFinset.card := by rw [←Set.ncard_coe_finset,coe_edgeFinset];omega
  exact Or.inr (isolated_edge H wCard label out separated
    (fun i=>full _ (source i).property) (fun _ _ edge=>edge) x y xy stock discrete)

#print axioms structure_or_cycle
end Erdos556External.C13UniversalTerminal
