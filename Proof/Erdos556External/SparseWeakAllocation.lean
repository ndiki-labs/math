module
import all Erdos556.OldAnchorRecruitment

/-! Private #556, Christian Hissibini.
First choose anchors for the actual injective weak-slot catalogue outside
the marks, then fix them while completing the strong slots. The two
different capacity requirements are preserved literally.
-/
namespace Erdos556External.SparseWeakAllocation

open Erdos556 DistinctRepresentatives
universe u

theorem select_sparse {V : Type u} {n t : Nat}
    (indices : Fin t → Fin n) (indexDistinct : Function.Injective indices)
    (choices : Fin n → List V) (banned : List V)
    (distinct : ∀ i,(choices i).Nodup)
    (weakEnough : ∀ j,t+banned.length ≤ (choices (indices j)).length)
    (strongEnough : ∀ i,(∀ j,indices j ≠ i) → n+banned.length ≤ (choices i).length) :
    ∃ chosen : Fin n → V,Function.Injective chosen ∧
      ∀ i,chosen i ∈ choices i ∧ chosen i ∉ banned := by
  classical
  let weakChoices := fun j => available (choices (indices j)) banned
  have weakDistinct : ∀ j,(weakChoices j).Nodup := fun j => (distinct (indices j)).filter _
  have weakCapacity : ∀ j,t ≤ (weakChoices j).length := by
    intro j
    have enough := weakEnough j
    have budget := available_budget (choices (indices j)) banned (distinct (indices j))
    change t ≤ (available (choices (indices j)) banned).length
    omega
  obtain ⟨used,base,_,_,fixedDistinct,_,sound,unfixed⟩ := OldAnchorRecruitment.allocate_indexed
    indices indexDistinct weakChoices weakDistinct weakCapacity
  have fixedMember : ∀ i x,base i=some x → x ∈ choices i := by
    intro i x fixed
    obtain ⟨j,equal,member⟩ := sound i x fixed
    have original := (mem_available x (choices (indices j)) banned).mp member
    simpa only [equal] using original.1
  have fixedFresh : ∀ i x,base i=some x → x ∉ banned := by
    intro i x fixed
    obtain ⟨j,_,member⟩ := sound i x fixed
    exact ((mem_available x (choices (indices j)) banned).mp member).2
  have remaining : ∀ i,base i=none → n+banned.length ≤ (choices i).length := by
    intro i none
    exact strongEnough i ((unfixed i).mp none)
  obtain ⟨chosen,injective,member,_⟩ := selectWithFixedAvoiding n choices base banned distinct
    fixedDistinct fixedMember fixedFresh remaining
  exact ⟨chosen,injective,member⟩

#check select_sparse
#print axioms select_sparse

end Erdos556External.SparseWeakAllocation
