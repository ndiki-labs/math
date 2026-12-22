module
import all Odd36SixDetourMissing

namespace Erdos556External.C36SixMissingCharge

open Finset Odd39TripleFanOrders Odd36SixDetourPlans
open scoped Classical BigOperators
set_option autoImplicit false

private theorem union_card (e f : Fin 16) (ePositive : e≠0) (fPositive : f≠0) (different : e≠f) :
    3≤({(code e.val).1,(code e.val).2,(code f.val).1,(code f.val).2} : Finset (Fin 7)).card := by
  have audit : ∀ e f : Fin 16,e≠0 → f≠0 → e≠f →
      3≤({(code e.val).1,(code e.val).2,(code f.val).1,(code f.val).2} : Finset (Fin 7)).card :=
    by decide +kernel
  exact audit e f ePositive fPositive different

theorem three {M : Finset (Fin 16)} (positive : 0∉M) (four : 4≤M.card)
    (rows : Fin 5→Fin 7) (once : Function.Injective rows) :
    3≤∑ i : Fin 5,holes M (rows i) := by
  classical
  let A : Finset (Fin 7) := Finset.univ.image rows
  let B : Finset (Fin 7) := Aᶜ
  have sizeA : A.card=5 := by simp [A,Finset.card_image_of_injective _ once]
  have sizeB : B.card=2 := by
    dsimp [B]
    rw [Finset.card_compl,sizeA,Fintype.card_fin]
  let paid := M.filter (fun e=>∃ i : Fin 5,incidents (rows i) e=true)
  let missed := M \ paid
  have outside {e : Fin 16} (miss : e∈missed) : (code e.val).1∈B ∧ (code e.val).2∈B := by
    have notOn (v : Fin 7) (edge : (code e.val).1=v ∨ (code e.val).2=v) : v∈B := by
      apply Finset.mem_compl.mpr
      intro present
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp present
      exact (Finset.mem_sdiff.mp miss).2 (Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp miss).1,i,by
          change decide ((code e.val).1=rows i ∨ (code e.val).2=rows i)=true
          exact decide_eq_true edge⟩)
    exact ⟨notOn _ (Or.inl rfl),notOn _ (Or.inr rfl)⟩
  have atMostOne : missed.card≤1 := by
    apply Finset.card_le_one.mpr
    intro e he f hf
    by_contra distinct
    have oe := outside he
    have of := outside hf
    have ePositive : e≠0 := fun eq=>positive (eq ▸ (Finset.mem_sdiff.mp he).1)
    have fPositive : f≠0 := fun eq=>positive (eq ▸ (Finset.mem_sdiff.mp hf).1)
    have within : ({(code e.val).1,(code e.val).2,(code f.val).1,(code f.val).2} : Finset (Fin 7))⊆B := by
      intro x member
      simp only [Finset.mem_insert,Finset.mem_singleton] at member
      rcases member with rfl|rfl|rfl|rfl
      · exact oe.1
      · exact oe.2
      · exact of.1
      exact of.2
    have more := (union_card e f ePositive fPositive distinct).trans (Finset.card_le_card within)
    omega
  have paidWithin : paid⊆M := Finset.filter_subset _ _
  have balance : missed.card+paid.card=M.card := Finset.card_sdiff_add_card_eq_card paidWithin
  let target := Σ i : Fin 5,{e : Fin 16 // e∈M ∧ incidents (rows i) e=true}
  let send (e : {e : Fin 16 // e∈paid}) : target :=
    ⟨Classical.choose (Finset.mem_filter.mp e.property).2,
      ⟨e.val,(Finset.mem_filter.mp e.property).1,Classical.choose_spec (Finset.mem_filter.mp e.property).2⟩⟩
  have injective : Function.Injective send := by
    intro e f same
    exact Subtype.ext (congrArg (fun t : target=>t.2.val) same)
  have charge := Fintype.card_le_of_injective send injective
  dsimp only [target] at charge
  rw [Fintype.card_sigma] at charge
  have cardPaid : Fintype.card {e : Fin 16 // e∈paid}=paid.card := Fintype.card_coe paid
  rw [cardPaid] at charge
  have right : (∑ i : Fin 5, Fintype.card {e : Fin 16 // e∈M ∧ incidents (rows i) e=true}) =
      ∑ i : Fin 5,holes M (rows i) := by
    apply Finset.sum_congr rfl
    intro i _
    unfold holes
    rw [Fintype.card_subtype]
    congr 1
    ext e
    simp
  rw [right] at charge
  omega

#print axioms three
end Erdos556External.C36SixMissingCharge
