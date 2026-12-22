module
import all Erdos556External.BridgeOrders
import all Erdos556External.SparseOrderedCycle

/-! Private #556, Christian Hissibini.
r85 bridge concentration when the marked witnesses lie in different
blocks. One ordinary bridge with codegree>=3 suffices. Its real list
index is constructed; all anchors avoid both parity marks.
-/
namespace Erdos556External.CrossMarkedBridgeCycle

open Erdos556 Erdos556Splices CommonNeighbourPools BridgeOrders

theorem cycle_with_cross_marked_bridge {N m : Nat} (positive : 0 < m)
    (vertices A B : List (Fin N)) (verticesDistinct : vertices.Nodup)
    (aDistinct : A.Nodup) (bDistinct : B.Nodup) (apart : Disjoint A B)
    (size : A.length+B.length=m) (aTwo : 2 ≤ A.length) (bTwo : 2 ≤ B.length)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (outside : ∀ w ∈ A++B,∀ z ∈ vertices,w ≠ z)
    (internalDegree : ∀ w z,Internal A B w z → m+1 ≤ (common vertices colour c w z).length)
    (a b u v x y : Fin N) (aIn : a ∈ vertices) (bIn : b ∈ vertices) (marksDifferent : a ≠ b)
    (parityEdge : colour a b=c) (uIn : u ∈ A) (vIn : v ∈ B)
    (exit : colour b u=c) (enter : colour v a=c)
    (xIn : x ∈ A) (yIn : y ∈ B) (ux : u ≠ x) (yv : y ≠ v)
    (bridge : 3 ≤ (common vertices colour c x y).length) :
    MonochromaticCycle (2*m+1) colour := by
  obtain ⟨order,distinct,subset,orderSize,first,last,chain,slot,slotX,slotY⟩ :=
    cross_marked_order A B aDistinct bDistinct apart aTwo bTwo u x y v uIn xIn yIn vIn ux yv
  have length : order.length=m := orderSize.trans size
  let witness : Fin m → Fin N := fun i => order[i.val]'(by omega)
  have witnessDistinct : Function.Injective witness := by
    intro i j equal
    exact Fin.ext (distinct.eq_of_getElem_eq (by omega) (by omega) equal)
  let bridgeSlot : Fin (m-1) := ⟨slot.val,by have bound := slot.isLt; omega⟩
  let indices : Fin 1 → Fin (m-1) := fun _ => bridgeSlot
  have indicesDistinct : Function.Injective indices := fun _ _ _ => Subsingleton.elim _ _
  have atX : witness ⟨bridgeSlot.val,by omega⟩=x := slotX
  have atY : witness ⟨bridgeSlot.val+1,by omega⟩=y := slotY
  have weakEnough : ∀ j,1+2 ≤ (common vertices colour c
      (witness ⟨(indices j).val,by omega⟩) (witness ⟨(indices j).val+1,by omega⟩)).length := by
    intro j
    change 3 ≤ (common vertices colour c
      (witness ⟨bridgeSlot.val,by omega⟩) (witness ⟨bridgeSlot.val+1,by omega⟩)).length
    rw [atX,atY]
    exact bridge
  have strongEnough : ∀ i : Fin (m-1),(∀ j,indices j ≠ i) → m+1 ≤
      (common vertices colour c (witness ⟨i.val,by omega⟩) (witness ⟨i.val+1,by omega⟩)).length := by
    intro i ordinary
    have step := IndexedPaths.chain_step chain i.val (by omega)
    change Internal A B (witness ⟨i.val,by omega⟩) (witness ⟨i.val+1,by omega⟩) ∨
      (witness ⟨i.val,by omega⟩=x ∧ witness ⟨i.val+1,by omega⟩=y) at step
    rcases step with internal | crossed
    · exact internalDegree _ _ internal
    · have same : (⟨i.val,by omega⟩ : Fin m)=⟨bridgeSlot.val,by omega⟩ :=
        witnessDistinct (crossed.1.trans atX.symm)
      have equal : bridgeSlot=i := Fin.ext (congrArg Fin.val same).symm
      exact False.elim (ordinary 0 equal)
  have witnessFirst : witness ⟨0,positive⟩=u := by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at first
    exact Option.some.inj first
  have witnessLast : witness ⟨m-1,by omega⟩=v := by
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at last
    simpa only [length] using Option.some.inj last
  exact SparseOrderedCycle.cycle_from_sparse_order positive vertices verticesDistinct colour symmetric c
    witness witnessDistinct (fun i z hz => outside _ (subset (List.getElem_mem _)) z hz)
    indices indicesDistinct weakEnough strongEnough a b aIn bIn marksDifferent parityEdge
    (by rw [witnessFirst]; exact exit) (by rw [witnessLast]; exact enter)

theorem cross_bridges_at_most_two {N m : Nat} (positive : 0 < m)
    (vertices A B : List (Fin N)) (verticesDistinct : vertices.Nodup)
    (aDistinct : A.Nodup) (bDistinct : B.Nodup) (apart : Disjoint A B)
    (size : A.length+B.length=m) (aTwo : 2 ≤ A.length) (bTwo : 2 ≤ B.length)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (outside : ∀ w ∈ A++B,∀ z ∈ vertices,w ≠ z)
    (internalDegree : ∀ w z,Internal A B w z → m+1 ≤ (common vertices colour c w z).length)
    (a b u v : Fin N) (aIn : a ∈ vertices) (bIn : b ∈ vertices) (marksDifferent : a ≠ b)
    (parityEdge : colour a b=c) (uIn : u ∈ A) (vIn : v ∈ B)
    (exit : colour b u=c) (enter : colour v a=c)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour) :
    ∀ x ∈ A,x ≠ u → ∀ y ∈ B,y ≠ v → (common vertices colour c x y).length ≤ 2 := by
  intro x hx xu y hy yv
  apply Nat.le_of_not_lt
  intro large
  exact cycleFree (cycle_with_cross_marked_bridge positive vertices A B verticesDistinct
    aDistinct bDistinct apart size aTwo bTwo colour symmetric c outside internalDegree
    a b u v x y aIn bIn marksDifferent parityEdge uIn vIn exit enter hx hy xu.symm yv (by omega))

#check cycle_with_cross_marked_bridge
#print axioms cycle_with_cross_marked_bridge
#check cross_bridges_at_most_two
#print axioms cross_bridges_at_most_two

end Erdos556External.CrossMarkedBridgeCycle
