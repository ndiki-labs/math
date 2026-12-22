module
import all Erdos556External.BridgeOrders

/-! Private #556, Christian Hissibini.
Construct the order when both marked witnesses are in A and two disjoint
ordinary bridges traverse B. The four endpoints in A remain distinct,
and both bridge slots are supplied as real consecutive list indices.
-/
namespace Erdos556External.TwoBridgeOrders

open Erdos556 Erdos556Splices DistinctRepresentatives BridgeOrders

theorem lift_slot {V : Type u} (P Q : List V) (x y : V)
    (i : Fin (P.length-1)) (atX : P[i.val]=x) (atY : P[i.val+1]=y) :
    ∃ j : Fin ((P++Q).length-1),(P++Q)[j.val]=x ∧ (P++Q)[j.val+1]=y := by
  have hi := i.isLt
  refine ⟨⟨i.val,by simp only [List.length_append]; omega⟩,?_,?_⟩
  · change (P++Q)[i.val]'(by simp only [List.length_append]; omega) = x
    rw [List.getElem_append_left (by omega)]
    exact atX
  · change (P++Q)[i.val+1]'(by simp only [List.length_append]; omega) = y
    rw [List.getElem_append_left (by omega)]
    exact atY

theorem same_marked_order {V : Type u} (A B : List V) (aDistinct : A.Nodup) (bDistinct : B.Nodup)
    (apart : Disjoint A B) (aFour : 4 ≤ A.length) (bTwo : 2 ≤ B.length)
    (u x w v y z : V) (uIn : u ∈ A) (xIn : x ∈ A) (wIn : w ∈ A) (vIn : v ∈ A)
    (yIn : y ∈ B) (zIn : z ∈ B) (markedDistinct : [u,x,w,v].Nodup) (yz : y ≠ z) :
    ∃ order : List V,order.Nodup ∧ order ⊆ A++B ∧ order.length=A.length+B.length ∧
      order.head?=some u ∧ order.getLast?=some v ∧
      Chain (fun p q => Internal A B p q ∨ (p=x ∧ q=y) ∨ (p=z ∧ q=w)) order ∧
      ∃ i j : Fin (order.length-1),i ≠ j ∧ order[i.val]=x ∧ order[i.val+1]=y ∧
        order[j.val]=z ∧ order[j.val+1]=w := by
  classical
  have uFresh := (List.nodup_cons.mp markedDistinct).1
  have afterU := (List.nodup_cons.mp markedDistinct).2
  have xFresh := (List.nodup_cons.mp afterU).1
  have afterX := (List.nodup_cons.mp afterU).2
  have wFresh := (List.nodup_cons.mp afterX).1
  have ux : u ≠ x := fun eq => uFresh (by simp [eq])
  have wu : w ≠ u := fun eq => uFresh (by simp [← eq])
  have wx : w ≠ x := fun eq => xFresh (by simp [← eq])
  have vu : v ≠ u := fun eq => uFresh (by simp [← eq])
  have vx : v ≠ x := fun eq => xFresh (by simp [← eq])
  have wv : w ≠ v := fun eq => wFresh (by simp [eq])
  let free := available A [u,x]
  have freeDistinct : free.Nodup := aDistinct.filter _
  have freeMember : ∀ p,p ∈ free ↔ p ∈ A ∧ p ≠ u ∧ p ≠ x := by
    intro p
    simp [free,mem_available]
  have freeSubset : free ⊆ A := fun _ hp => ((freeMember _).mp hp).1
  have preSubset : [u,x] ⊆ A := by
    intro p hp
    rcases List.mem_cons.mp hp with pu | px
    · simpa [pu] using uIn
    · have eq : p=x := by simpa using px
      simpa [eq] using xIn
  have preDistinct : [u,x].Nodup := by simp [ux]
  have preFreeApart : Disjoint [u,x] free := by
    intro p hp q hq equal
    have qInfo := (freeMember q).mp hq
    have notBanned : q ∉ [u,x] := by simp [qInfo.2.1,qInfo.2.2]
    exact notBanned (equal ▸ hp)
  have joinedA : ([u,x]++free).Nodup := List.nodup_append.mpr ⟨preDistinct,freeDistinct,preFreeApart⟩
  have sameA : [u,x]++free ⊆ A := by
    intro p hp
    exact (List.mem_append.mp hp).elim (preSubset (a := p)) (freeSubset (a := p))
  have upper := joinedA.length_le_of_subset sameA
  have lower := available_budget A [u,x] aDistinct
  change A.length ≤ free.length+[u,x].length at lower
  simp only [List.length_append,List.length_cons,List.length_nil] at upper lower
  have freeSize : free.length+2=A.length := by omega
  have freeTwo : 2 ≤ free.length := by omega
  obtain ⟨right,rightDistinct,rightSize,rightSubset,rightFirst,rightLast⟩ :=
    UniformAlternating.prescribed_order free freeDistinct free.length freeTwo (Nat.le_refl _) w v
      ((freeMember w).mpr ⟨wIn,wu,wx⟩) ((freeMember v).mpr ⟨vIn,vu,vx⟩) wv
  obtain ⟨middle,middleDistinct,middleSize,middleSubset,middleFirst,middleLast⟩ :=
    UniformAlternating.prescribed_order B bDistinct B.length bTwo (Nat.le_refl _) y z yIn zIn yz
  have rightInA : right ⊆ A := List.Subset.trans rightSubset freeSubset
  let edge := fun p q => Internal A B p q ∨ (p=x ∧ q=y) ∨ (p=z ∧ q=w)
  have preChain : Chain edge [u,x] := .cons (Or.inl ⟨ux,Or.inl ⟨uIn,xIn⟩⟩) (.single x)
  have middleChain : Chain edge middle := by
    apply complete_chain B middle edge middleDistinct middleSubset
    intro p hp q hq diff
    exact Or.inl ⟨diff,Or.inr ⟨hp,hq⟩⟩
  have rightChain : Chain edge right := by
    apply complete_chain A right edge rightDistinct rightInA
    intro p hp q hq diff
    exact Or.inl ⟨diff,Or.inl ⟨hp,hq⟩⟩
  have preLast : [u,x].getLast?=some x := rfl
  have prefixChain := joinChain preChain middleChain preLast middleFirst (Or.inr (Or.inl ⟨rfl,rfl⟩))
  have prefixLast : ([u,x]++middle).getLast?=some z := by
    obtain ⟨tail,rfl⟩ := List.head?_eq_some_iff.mp middleFirst
    simpa [List.getLast?_append] using middleLast
  have wholeChain := joinChain prefixChain rightChain prefixLast rightFirst (Or.inr (Or.inr ⟨rfl,rfl⟩))
  have prefixDistinct : ([u,x]++middle).Nodup := List.nodup_append.mpr
    ⟨preDistinct,middleDistinct,fun p hp q hq => apart p (preSubset hp) q (middleSubset hq)⟩
  have wholeDistinct : (([u,x]++middle)++right).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨prefixDistinct,rightDistinct,?_⟩
    intro p hp q hq
    rcases List.mem_append.mp hp with pre | mid
    · exact preFreeApart p pre q (rightSubset hq)
    · exact (apart q (rightInA hq) p (middleSubset mid)).symm
  obtain ⟨firstSlot,atX,atY⟩ := append_bridge_slot [u,x] middle x y preLast middleFirst
  obtain ⟨i,slotX,slotY⟩ := lift_slot ([u,x]++middle) right x y firstSlot atX atY
  obtain ⟨j,slotZ,slotW⟩ := append_bridge_slot ([u,x]++middle) right z w prefixLast rightFirst
  have differentSlots : i ≠ j := by
    intro equal
    subst j
    exact apart x xIn z zIn (slotX.symm.trans slotZ)
  refine ⟨([u,x]++middle)++right,wholeDistinct,?_,?_,rfl,?_,wholeChain,
    i,j,differentSlots,slotX,slotY,slotZ,slotW⟩
  · intro p hp
    rcases List.mem_append.mp hp with before | after
    · rcases List.mem_append.mp before with pre | mid
      · exact List.mem_append_left _ (preSubset pre)
      · exact List.mem_append_right _ (middleSubset mid)
    · exact List.mem_append_left _ (rightInA after)
  · simp only [List.length_append,List.length_cons,List.length_nil,middleSize,rightSize]
    omega
  · simp [List.getLast?_cons,List.getLast?_append,rightLast]

#check lift_slot
#print axioms lift_slot
#check same_marked_order
#print axioms same_marked_order

end Erdos556External.TwoBridgeOrders
