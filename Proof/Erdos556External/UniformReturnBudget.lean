module
import all Erdos556External.UniformAlternating

/-! Private #556, Christian Hissibini.
The opposite-reserve two-path construction joins the paths with a witness
outside the anchor set. Count only actual forbidden anchors, not that
additional witness. This realizes ReturnFor under an explicit support
cover, preserving the exact same witness family in the return interface.
-/
namespace Erdos556External.UniformReturnBudget

open Erdos556 CommonNeighbourPools

theorem realize_return {N q g : Nat}
    (colour : EdgeColouring N) (c : Fin 3)
    (inside : OddWindows.Path (fun u v => colour u v=c) q)
    (W order : Fin g → Fin N) (positiveG : 0 < g) (positiveQ : 0 < q)
    (orderDistinct : Function.Injective order) (inFamily : ∀ i,∃ j,order i=W j)
    (witnessFresh : ∀ i j,inside.vertex i ≠ order j)
    (choices : Fin (g-1) → List (Fin N)) (banned : List (Fin N))
    (choicesDistinct : ∀ i,(choices i).Nodup)
    (enough : ∀ i,banned.length+(g-1) ≤ (choices i).length)
    (common : ∀ i x,x ∈ choices i → colour (order ⟨i.val,by omega⟩) x=c ∧
      colour x (order ⟨i.val+1,by omega⟩)=c)
    (outsideWitnesses : ∀ i x,x ∈ choices i → ∀ j,order j ≠ x)
    (cover : ∀ i j,inside.vertex i ∈ choices j → inside.vertex i ∈ banned)
    (exit : colour (inside.vertex ⟨q-1,by omega⟩) (order ⟨0,positiveG⟩)=c)
    (enter : colour (order ⟨g-1,by omega⟩) (inside.vertex ⟨0,positiveQ⟩)=c) :
    Nonempty (OddReturn.ReturnFor colour c inside W) := by
  obtain ⟨anchors,anchorsDistinct,selected⟩ := DistinctRepresentatives.selectAvoiding
    (g-1) choices banned choicesDistinct (by intro i; have size := enough i; omega)
  let chain : OddReturn.ReservedChain (fun u v => colour u v=c) g := {
    witness := order
    anchor := anchors
    witnessesDistinct := orderDistinct
    anchorsDistinct := anchorsDistinct
    disjoint := fun i j => outsideWitnesses j _ (selected j).1 i
    enter := fun i => (common i _ (selected i).1).1
    leave := fun i => (common i _ (selected i).1).2 }
  have fresh : ∀ i j,inside.vertex i ≠ anchors j := by
    intro i j equal
    apply (selected j).2
    have member : inside.vertex i ∈ choices j := by rw [equal]; exact (selected j).1
    have forbidden := cover i j member
    rwa [equal] at forbidden
  exact ⟨{
    chain := chain
    witnessesInFamily := inFamily
    positiveWitnesses := positiveG
    positivePath := positiveQ
    witnessFresh := witnessFresh
    anchorFresh := fresh
    exit := exit
    enter := enter }⟩

theorem close_from_budget {N D k m d : Nat} (two : 2 ≤ k)
    (exactLength : D+2*k=2*m+1)
    (vertices family banned : List (Fin N)) (verticesDistinct : vertices.Nodup)
    (familyDistinct : family.Nodup) (enoughFamily : k ≤ family.length)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (inside : OddWindows.Path (fun u v => colour u v=c) (D+1))
    (outside : ∀ w ∈ family,∀ x ∈ vertices,w ≠ x)
    (witnessFresh : ∀ i,∀ w ∈ family,inside.vertex i ≠ w)
    (degree : ∀ w ∈ family,vertices.length ≤ (neighbours vertices colour c w).length+d)
    (capacity : banned.length+(k-1)+2*d ≤ vertices.length)
    (cover : ∀ i,inside.vertex i ∈ vertices → inside.vertex i ∈ banned)
    (u v : Fin N) (uIn : u ∈ family) (vIn : v ∈ family) (different : u ≠ v)
    (exit : colour (inside.vertex ⟨D,by omega⟩) u=c)
    (enter : colour v (inside.vertex ⟨0,by omega⟩)=c) :
    MonochromaticCycle (2*m+1) colour := by
  obtain ⟨order,distinct,size,subset,first,last⟩ := UniformAlternating.prescribed_order
    family familyDistinct k two enoughFamily u v uIn vIn different
  let orderFn : Fin k → Fin N := fun i => order[i.val]'(by omega)
  have orderDistinct : Function.Injective orderFn := by
    intro i j same
    exact Fin.ext (distinct.eq_of_getElem_eq (by omega) (by omega) same)
  have orderIn : ∀ i,orderFn i ∈ family := fun _ => subset (List.getElem_mem _)
  have orderFirst : orderFn ⟨0,by omega⟩=u := by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at first
    exact Option.some.inj first
  have orderLast : orderFn ⟨k-1,by omega⟩=v := by
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at last
    simpa only [size] using Option.some.inj last
  let choices := fun i : Fin (k-1) => common vertices colour c
    (orderFn ⟨i.val,by omega⟩) (orderFn ⟨i.val+1,by omega⟩)
  have enough : ∀ i,banned.length+(k-1) ≤ (choices i).length := by
    intro i
    have firstDegree := degree _ (orderIn ⟨i.val,by omega⟩)
    have secondDegree := degree _ (orderIn ⟨i.val+1,by omega⟩)
    have overlap := degree_intersection vertices colour c
      (orderFn ⟨i.val,by omega⟩) (orderFn ⟨i.val+1,by omega⟩)
    change banned.length+(k-1) ≤ (common vertices colour c
      (orderFn ⟨i.val,by omega⟩) (orderFn ⟨i.val+1,by omega⟩)).length
    omega
  obtain ⟨back⟩ := realize_return colour c inside orderFn orderFn (by omega) (by omega)
    orderDistinct (fun i => ⟨i,rfl⟩) (fun i j => witnessFresh i _ (orderIn j))
    choices banned (fun _ => common_distinct _ _ _ _ _ verticesDistinct) enough
    (fun i x hx => common_transition vertices colour symmetric c _ _ x hx)
    (fun i x hx j => outside _ (orderIn j) x ((mem_common _ _ _ _ _ _).mp hx).1)
    (fun i j hx => cover i ((mem_common _ _ _ _ _ _).mp hx).1)
    (by rw [orderFirst]; exact exit) (by rw [orderLast]; exact enter)
  exact back.closeOdd exactLength

#check realize_return
#print axioms realize_return
#check close_from_budget
#print axioms close_from_budget

end Erdos556External.UniformReturnBudget
