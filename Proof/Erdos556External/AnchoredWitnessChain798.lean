module
import all Erdos556External.WeakSlotCatalogue
import all Erdos556External.SparseWeakAllocation

/-! Private #556, Christian Hissibini.
r85 recruitment, three-connected branch: weak lists have306 real choices
and the strong lists m+1. After reserving the two parity marks, the proved
weak catalogue is allocated first and all strong slots are completed.
This constructs a real alternating simple chain; marks are still supplied.
-/
namespace Erdos556External.AnchoredWitnessChain798

open Erdos556 Erdos556Splices CommonNeighbourPools LowBandStructure798
open Erdos556External.OptimalWitnessOrder Erdos556External.WeakTails

theorem allocate_chain {N : Nat} (m : Nat) (positive : 0 < m)
    (vertices : List (Fin N)) (verticesDistinct : vertices.Nodup)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (order : List (Fin N)) (distinct : order.Nodup) (size : order.length=m)
    (chain : Chain (Strong vertices colour c 306) order)
    (budget : weakCount (weakOf (Strong vertices colour c (m+1))) order ≤ 304)
    (outside : ∀ u ∈ order,∀ x ∈ vertices,u ≠ x) (a b : Fin N) :
    ∃ allocated : OddReturn.ReservedChain (fun u v => colour u v=c) m,
      (∀ i,allocated.witness i=order[i.val]) ∧
      ∀ i,allocated.anchor i ∈ vertices ∧ allocated.anchor i ≠ a ∧ allocated.anchor i ≠ b := by
  classical
  subst m
  let p := IndexedPaths.ofList order ⟨distinct,chain⟩ rfl
  let weak := weakOf (Strong vertices colour c (order.length+1))
  obtain ⟨t,indices,count,indexDistinct,covered⟩ := WeakSlotCatalogue.catalogue weak order distinct
  let choices := fun i : Fin (order.length-1) => common vertices colour c
    (p.vertex ⟨i.val,by omega⟩) (p.vertex ⟨i.val+1,by omega⟩)
  have choicesDistinct : ∀ i,(choices i).Nodup := fun i => common_distinct _ _ _ _ _ verticesDistinct
  have choicesLow : ∀ i,306 ≤ (choices i).length := fun i => (p.step i).2
  have weakEnough : ∀ j,t+[a,b].length ≤ (choices (indices j)).length := by
    intro j
    have low := choicesLow (indices j)
    have bound : t ≤ 304 := Nat.le_trans count budget
    simp only [List.length_cons,List.length_nil]
    omega
  have strongEnough : ∀ i,(∀ j,indices j ≠ i) →
      (order.length-1)+[a,b].length ≤ (choices i).length := by
    intro i absent
    have strong : Strong vertices colour c (order.length+1)
        (p.vertex ⟨i.val,by omega⟩) (p.vertex ⟨i.val+1,by omega⟩) := by
      apply Classical.byContradiction
      intro notStrong
      have isWeak : weak order[i.val] order[i.val+1]=true := by
        change weakOf (Strong vertices colour c (order.length+1))
          (p.vertex ⟨i.val,by omega⟩) (p.vertex ⟨i.val+1,by omega⟩)=true
        simp [weakOf,notStrong]
      obtain ⟨j,equal⟩ := (covered i).mp isWeak
      exact absent j equal
    have degree : order.length+1 ≤ (choices i).length := strong.2
    change (order.length-1)+[a,b].length ≤ (choices i).length
    simp only [List.length_cons,List.length_nil]
    omega
  obtain ⟨anchors,anchorDistinct,selected⟩ := SparseWeakAllocation.select_sparse indices indexDistinct
    choices [a,b] choicesDistinct weakEnough strongEnough
  let allocated : OddReturn.ReservedChain (fun u v => colour u v=c) order.length := {
    witness := p.vertex
    anchor := anchors
    witnessesDistinct := p.injective
    anchorsDistinct := anchorDistinct
    disjoint := by
      intro i j
      have member := (mem_common vertices colour c _ _ _).mp (selected j).1
      exact outside _ (List.getElem_mem _) _ member.1
    enter := fun i => (common_transition vertices colour symmetric c _ _ _ (selected i).1).1
    leave := fun i => (common_transition vertices colour symmetric c _ _ _ (selected i).1).2 }
  refine ⟨allocated,fun _ => rfl,?_⟩
  intro i
  have member := (mem_common vertices colour c _ _ _).mp (selected i).1
  have fresh := (selected i).2
  change anchors i ∈ vertices ∧ anchors i ≠ a ∧ anchors i ≠ b
  exact ⟨member.1,fun equal => fresh (by simp [equal]),fun equal => fresh (by simp [equal])⟩

#check allocate_chain
#print axioms allocate_chain

end Erdos556External.AnchoredWitnessChain798
