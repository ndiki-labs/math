module
import all Erdos556External.TwoBridgeOrders
import all Erdos556External.SparseOrderedCycle
import all Erdos556External.CutStarCleaning

/-! Private #556, Christian Hissibini.
r85 bridge concentration when the marked witnesses lie in one block.
Two ordinary disjoint bridges of codegree>=4 construct the forbidden
cycle. The exceptional slots are the actual indices of the built order.
-/
namespace Erdos556External.SameMarkedBridgeCycle

open Erdos556 Erdos556Splices CommonNeighbourPools BridgeOrders

theorem cycle_with_two_bridges {N m : Nat} (positive : 0 < m)
    (vertices A B : List (Fin N)) (verticesDistinct : vertices.Nodup)
    (aDistinct : A.Nodup) (bDistinct : B.Nodup) (apart : Disjoint A B)
    (size : A.length+B.length=m) (aFour : 4 ≤ A.length) (bTwo : 2 ≤ B.length)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (outside : ∀ w ∈ A++B,∀ z ∈ vertices,w ≠ z)
    (internalDegree : ∀ w z,Internal A B w z → m+1 ≤ (common vertices colour c w z).length)
    (a b u v x y w z : Fin N) (aIn : a ∈ vertices) (bIn : b ∈ vertices) (marksDifferent : a ≠ b)
    (parityEdge : colour a b=c) (uIn : u ∈ A) (vIn : v ∈ A)
    (exit : colour b u=c) (enter : colour v a=c)
    (xIn : x ∈ A) (wIn : w ∈ A) (yIn : y ∈ B) (zIn : z ∈ B)
    (markedDistinct : [u,x,w,v].Nodup) (yz : y ≠ z)
    (bridgeXY : 4 ≤ (common vertices colour c x y).length)
    (bridgeWZ : 4 ≤ (common vertices colour c w z).length) :
    MonochromaticCycle (2*m+1) colour := by
  obtain ⟨order,distinct,subset,orderSize,first,last,chain,i,j,slotsDifferent,slotX,slotY,slotZ,slotW⟩ :=
    TwoBridgeOrders.same_marked_order A B aDistinct bDistinct apart aFour bTwo
      u x w v y z uIn xIn wIn vIn yIn zIn markedDistinct yz
  have length : order.length=m := orderSize.trans size
  let witness : Fin m → Fin N := fun n => order[n.val]'(by omega)
  have witnessDistinct : Function.Injective witness := by
    intro s t equal
    exact Fin.ext (distinct.eq_of_getElem_eq (by omega) (by omega) equal)
  let iSlot : Fin (m-1) := ⟨i.val,by have bound := i.isLt; omega⟩
  let jSlot : Fin (m-1) := ⟨j.val,by have bound := j.isLt; omega⟩
  have different : iSlot ≠ jSlot := by
    intro equal
    apply slotsDifferent
    apply Fin.ext
    exact congrArg (fun s : Fin (m-1) => s.val) equal
  let indices : Fin 2 → Fin (m-1) := Fin.cases iSlot (fun _ => jSlot)
  have indexDistinct : Function.Injective indices := by
    intro p q
    refine Fin.cases ?_ (fun p => ?_) p
    · refine Fin.cases ?_ (fun q => ?_) q
      · intro _; rfl
      · intro equal
        exact False.elim (different (by simpa [indices] using equal))
    · refine Fin.cases ?_ (fun q => ?_) q
      · intro equal
        exact False.elim (different (by simpa [indices] using equal.symm))
      · intro _
        exact congrArg Fin.succ (Subsingleton.elim p q)
  have atX : witness ⟨iSlot.val,by omega⟩=x := slotX
  have atY : witness ⟨iSlot.val+1,by omega⟩=y := slotY
  have atZ : witness ⟨jSlot.val,by omega⟩=z := slotZ
  have atW : witness ⟨jSlot.val+1,by omega⟩=w := slotW
  have weakEnough : ∀ n,2+2 ≤ (common vertices colour c
      (witness ⟨(indices n).val,by omega⟩) (witness ⟨(indices n).val+1,by omega⟩)).length := by
    intro n
    refine Fin.cases ?_ (fun _ => ?_) n
    · change 4 ≤ (common vertices colour c
        (witness ⟨iSlot.val,by omega⟩) (witness ⟨iSlot.val+1,by omega⟩)).length
      rw [atX,atY]
      exact bridgeXY
    · change 4 ≤ (common vertices colour c
        (witness ⟨jSlot.val,by omega⟩) (witness ⟨jSlot.val+1,by omega⟩)).length
      rw [atZ,atW]
      simpa only [common,Bool.and_comm] using bridgeWZ
  have strongEnough : ∀ s : Fin (m-1),(∀ n,indices n ≠ s) → m+1 ≤
      (common vertices colour c (witness ⟨s.val,by omega⟩) (witness ⟨s.val+1,by omega⟩)).length := by
    intro s ordinary
    have step := IndexedPaths.chain_step chain s.val (by omega)
    change Internal A B (witness ⟨s.val,by omega⟩) (witness ⟨s.val+1,by omega⟩) ∨
      (witness ⟨s.val,by omega⟩=x ∧ witness ⟨s.val+1,by omega⟩=y) ∨
      (witness ⟨s.val,by omega⟩=z ∧ witness ⟨s.val+1,by omega⟩=w) at step
    rcases step with internal | firstBridge | secondBridge
    · exact internalDegree _ _ internal
    · have same : (⟨s.val,by omega⟩ : Fin m)=⟨iSlot.val,by omega⟩ :=
        witnessDistinct (firstBridge.1.trans atX.symm)
      have equal : iSlot=s := Fin.ext (congrArg Fin.val same).symm
      exact False.elim (ordinary 0 equal)
    · have same : (⟨s.val,by omega⟩ : Fin m)=⟨jSlot.val,by omega⟩ :=
        witnessDistinct (secondBridge.1.trans atZ.symm)
      have equal : jSlot=s := Fin.ext (congrArg Fin.val same).symm
      exact False.elim (ordinary 1 equal)
  have witnessFirst : witness ⟨0,positive⟩=u := by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at first
    exact Option.some.inj first
  have witnessLast : witness ⟨m-1,by omega⟩=v := by
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at last
    simpa only [length] using Option.some.inj last
  exact SparseOrderedCycle.cycle_from_sparse_order positive vertices verticesDistinct colour symmetric c
    witness witnessDistinct (fun n p hp => outside _ (subset (List.getElem_mem _)) p hp)
    indices indexDistinct weakEnough strongEnough a b aIn bIn marksDifferent parityEdge
    (by rw [witnessFirst]; exact exit) (by rw [witnessLast]; exact enter)

theorem no_matching_of_two_bridges {N m : Nat} (positive : 0 < m)
    (vertices A B : List (Fin N)) (verticesDistinct : vertices.Nodup)
    (aDistinct : A.Nodup) (bDistinct : B.Nodup) (apart : Disjoint A B)
    (size : A.length+B.length=m) (aFour : 4 ≤ A.length) (bTwo : 2 ≤ B.length)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (outside : ∀ w ∈ A++B,∀ z ∈ vertices,w ≠ z)
    (internalDegree : ∀ w z,Internal A B w z → m+1 ≤ (common vertices colour c w z).length)
    (a b u v : Fin N) (aIn : a ∈ vertices) (bIn : b ∈ vertices) (marksDifferent : a ≠ b)
    (parityEdge : colour a b=c) (uIn : u ∈ A) (vIn : v ∈ A) (uv : u ≠ v)
    (exit : colour b u=c) (enter : colour v a=c)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour) :
    ∀ x ∈ A,x ≠ u → x ≠ v → ∀ y ∈ B,∀ w ∈ A,w ≠ u → w ≠ v → ∀ z ∈ B,
      4 ≤ (common vertices colour c x y).length → 4 ≤ (common vertices colour c w z).length →
      x=w ∨ y=z := by
  intro x hx xu xv y hy w hw wu wv z hz xy wz
  by_cases xw : x=w
  · exact Or.inl xw
  · by_cases yz : y=z
    · exact Or.inr yz
    · have allDistinct : [u,x,w,v].Nodup := by
        simp [xv,wv,uv,xw,Ne.symm xu,Ne.symm wu]
      exact False.elim (cycleFree (cycle_with_two_bridges positive vertices A B verticesDistinct
        aDistinct bDistinct apart size aFour bTwo colour symmetric c outside internalDegree
        a b u v x y w z aIn bIn marksDifferent parityEdge uIn vIn exit enter hx hw hy hz allDistinct yz xy wz))

#check cycle_with_two_bridges
#print axioms cycle_with_two_bridges
#check no_matching_of_two_bridges
#print axioms no_matching_of_two_bridges

end Erdos556External.SameMarkedBridgeCycle
