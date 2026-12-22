module
import all C13F0Transport
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.NormNum

/-! Christian Hissibini, private. The complement of an independent
seven-set consumes twenty-one of the at most twenty-four missing edges
on thirteen vertices. Its six-by-seven cut therefore has at most three
holes in the original graph. -/
namespace Erdos556External.C13IndependentSevenKernel

open SimpleGraph C13F0Transport
open scoped Classical
set_option autoImplicit false

theorem kernel {V : Type} [Fintype V] (G : SimpleGraph V)
    (order : Fintype.card V=13) (many : 53<G.edgeSet.ncard)
    (I : Finset V) (seven : I.card=7) (independent : ∀ x∈I,∀ y∈I,¬G.Adj x y) :
    Nonempty (Kernel G) := by
  classical
  let J := (Finset.univ : Finset V) \ I
  have bCard : Fintype.card ↥I=7 := by rw [Fintype.card_coe,seven]
  have aCard : Fintype.card ↥J=6 := by
    rw [Fintype.card_coe]
    unfold J
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,order,seven]
  let sourceA := (finCongr aCard).symm.trans (Fintype.equivFin ↥J).symm
  let sourceB := (finCongr bCard).symm.trans (Fintype.equivFin ↥I).symm
  let A : Fin 6 ↪ V := ⟨Subtype.val ∘ sourceA,Subtype.val_injective.comp sourceA.injective⟩
  let B : Fin 7 ↪ V := ⟨Subtype.val ∘ sourceB,Subtype.val_injective.comp sourceB.injective⟩
  have aAway (i : Fin 6) : A i∉I := (Finset.mem_sdiff.mp (sourceA i).property).2
  have bIn (i : Fin 7) : B i∈I := (sourceB i).property
  have apart (i : Fin 6) (j : Fin 7) : A i≠B j := fun same=>aAway i (same.symm ▸ bIn j)
  let missing := Finset.univ.filter (fun ij : Fin 6 × Fin 7=>¬G.Adj (A ij.1) (B ij.2))
  let within (pair : ↥((⊤ : SimpleGraph (Fin 7)).edgeFinset)) : ↥Gᶜ.edgeFinset := by
    refine ⟨pair.val.map B,?_⟩
    obtain ⟨⟨r,s⟩,eq⟩ := Quot.exists_rep pair.val
    change s(r,s)=pair.val at eq
    have topMem : s(r,s)∈(⊤ : SimpleGraph (Fin 7)).edgeFinset := by rw [eq];exact pair.property
    have edge := mem_edgeFinset.mp topMem
    rw [←eq]
    exact mem_edgeFinset.mpr ⟨fun equal=>edge (B.injective equal),independent _ (bIn r) _ (bIn s)⟩
  let across (pair : ↥missing) : ↥Gᶜ.edgeFinset :=
    ⟨s(A pair.val.1,B pair.val.2),mem_edgeFinset.mpr ⟨apart _ _,(Finset.mem_filter.mp pair.property).2⟩⟩
  let add := Sum.elim within across
  have injective : Function.Injective add := by
    rintro (u|u) (v|v) same
    · have eq : u.val.map B=v.val.map B := congrArg Subtype.val same
      exact congrArg Sum.inl (Subtype.ext (Sym2.map.injective B.injective eq))
    · obtain ⟨⟨r,s⟩,eq⟩ := Quot.exists_rep u.val
      have pair : u.val.map B=s(A v.val.1,B v.val.2) := congrArg Subtype.val same
      rw [←eq] at pair
      rcases Sym2.eq_iff.mp pair with ⟨hit,_⟩ | ⟨_,hit⟩
      · exact (apart _ _ hit.symm).elim
      exact (apart _ _ hit.symm).elim
    · obtain ⟨⟨r,s⟩,eq⟩ := Quot.exists_rep v.val
      have pair : v.val.map B=s(A u.val.1,B u.val.2) := congrArg Subtype.val same.symm
      rw [←eq] at pair
      rcases Sym2.eq_iff.mp pair with ⟨hit,_⟩ | ⟨_,hit⟩
      · exact (apart _ _ hit.symm).elim
      exact (apart _ _ hit.symm).elim
    have pair : s(A u.val.1,B u.val.2)=s(A v.val.1,B v.val.2) := congrArg Subtype.val same
    rcases Sym2.eq_iff.mp pair with ⟨x,y⟩|⟨swap,_⟩
    · exact congrArg Sum.inr (Subtype.ext (Prod.ext (A.injective x) (B.injective y)))
    exact (apart _ _ swap).elim
  have count := Fintype.card_le_of_injective add injective
  rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe,
    card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin] at count
  have all := Finset.card_union_add_card_inter G.edgeFinset Gᶜ.edgeFinset
  rw [←edgeFinset_sup,←edgeFinset_inf] at all
  simp only [←Set.ncard_coe_finset,coe_edgeFinset,sup_compl_eq_top,inf_compl_eq_bot] at all
  have topCard : (⊤ : SimpleGraph V).edgeSet.ncard=78 := by
    rw [←coe_edgeFinset,Set.ncard_coe_finset,card_edgeFinset_top_eq_card_choose_two,order]
    decide
  have empty : (⊥ : SimpleGraph V).edgeSet.ncard=0 := by simp
  rw [topCard,empty,Nat.add_zero,←coe_edgeFinset,Set.ncard_coe_finset,←coe_edgeFinset,Set.ncard_coe_finset] at all
  rw [←coe_edgeFinset,Set.ncard_coe_finset] at many
  refine ⟨⟨A,B,apart,?_⟩⟩
  change missing.card≤3
  norm_num [Nat.choose] at count all
  omega

#print axioms kernel
end Erdos556External.C13IndependentSevenKernel
