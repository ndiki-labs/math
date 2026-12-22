module
import all Erdos556External.BoundedWitnessOrder798

/-! Private #556, Christian Hissibini.
Turn the proved weak-step count into an injective, exhaustive catalogue of
the actual slots. This supplies the finite family needed for allocation;
its coverage is proved, rather than supplied as a script result.
-/
namespace Erdos556External.WeakSlotCatalogue

open Erdos556External.OptimalWitnessOrder Erdos556External.WeakTails
open scoped Classical
universe u

theorem index_mem_tails {V : Type u} (weak : V → V → Bool) (vertices : List V)
    (i : Nat) (inside : i+1 < vertices.length) (isWeak : weak vertices[i] vertices[i+1]=true) :
    vertices[i] ∈ tails weak vertices := by
  induction vertices generalizing i with
  | nil => simp at inside
  | cons x xs ih =>
    cases xs with
    | nil => simp at inside
    | cons y ys =>
      cases i with
      | zero =>
        have first : weak x y=true := by simpa using isWeak
        simp [tails,first]
      | succ i =>
        have member := ih i (by simpa using inside) isWeak
        cases h : weak x y <;> simp [tails,h,member]

theorem list_carrier_card {V : Type u} [Fintype V] (vertices : List V) (distinct : vertices.Nodup) :
    Fintype.card {v : V // v ∈ vertices}=vertices.length := by
  classical
  let equivalence : {v : V // v ∈ vertices} ≃ {v : V // v ∈ vertices.toFinset} :=
    Equiv.subtypeEquivRight (fun _ => by simp)
  have cardinal := Fintype.card_congr equivalence
  rw [Fintype.card_coe,List.toFinset_card_of_nodup distinct] at cardinal
  exact cardinal

theorem catalogue {V : Type u} [Fintype V] (weak : V → V → Bool)
    (vertices : List V) (distinct : vertices.Nodup) :
    ∃ (t : Nat) (indices : Fin t → Fin (vertices.length-1)),
      t ≤ weakCount weak vertices ∧ Function.Injective indices ∧
      ∀ i : Fin (vertices.length-1),
        weak vertices[i.val] vertices[i.val+1]=true ↔ ∃ j,indices j=i := by
  classical
  let slotWeak := fun i : Fin (vertices.length-1) => weak vertices[i.val] vertices[i.val+1]=true
  let Slots := {i : Fin (vertices.length-1) // slotWeak i}
  let bad := tails weak vertices
  let map : Slots → {v : V // v ∈ bad} := fun i =>
    ⟨vertices[i.val.val],index_mem_tails weak vertices i.val.val (by have h := i.val.isLt; omega) i.property⟩
  have injective : Function.Injective map := by
    intro i j equal
    apply Subtype.ext
    apply Fin.ext
    exact distinct.eq_of_getElem_eq (by have h := i.val.isLt; omega)
      (by have h := j.val.isLt; omega) (congrArg Subtype.val equal)
  have cardinal := Fintype.card_le_of_injective map injective
  have badCard : Fintype.card {v : V // v ∈ bad}=weakCount weak vertices := by
    rw [list_carrier_card bad ((tails_sublist weak vertices).nodup distinct),tails_count]
  have count : Fintype.card Slots ≤ weakCount weak vertices := by
    rw [badCard] at cardinal
    exact cardinal
  let equivalence : Fin (Fintype.card Slots) ≃ Slots := (Fintype.equivFin Slots).symm
  let indices := fun j => (equivalence j).val
  refine ⟨Fintype.card Slots,indices,count,?_,?_⟩
  · exact Subtype.val_injective.comp equivalence.injective
  · intro i
    constructor
    · intro isWeak
      exact ⟨equivalence.symm ⟨i,isWeak⟩,congrArg Subtype.val (equivalence.apply_symm_apply _)⟩
    · rintro ⟨j,equal⟩
      exact equal ▸ (equivalence j).property

#check catalogue
#print axioms catalogue

end Erdos556External.WeakSlotCatalogue
