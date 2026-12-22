module
import all Erdos556External.UniformAlternating
import all Erdos556.AnchorAllocation

/-! Private #556, Christian Hissibini.
r85 opposite reserves, "Raccorder un ou deux chemins avec des défauts
bornés": the single-path case. The path is real and its two end
attachments are supplied; the witness order and all internal anchors
are constructed from full-reserve degrees. Path existence is upstream.
-/
namespace Erdos556External.BoundedDefectReturn

open Erdos556 CommonNeighbourPools

theorem close_single_path {N D k m d : Nat} (two : 2 ≤ k) (atMost : k ≤ m)
    (exactLength : D+2*k=2*m+1)
    (vertices family : List (Fin N)) (verticesDistinct : vertices.Nodup)
    (familyDistinct : family.Nodup) (enoughFamily : k ≤ family.length)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (inside : OddWindows.Path (fun u v => colour u v=c) (D+1))
    (outside : ∀ w ∈ family,∀ x ∈ vertices,w ≠ x)
    (witnessFresh : ∀ i,∀ w ∈ family,inside.vertex i ≠ w)
    (degree : ∀ w ∈ family,vertices.length ≤ (neighbours vertices colour c w).length+d)
    (capacity : 2*m+1-k+2*d ≤ vertices.length)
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
  have enough : ∀ i,2*m-k+1 ≤ (choices i).length := by
    intro i
    have firstDegree := degree _ (orderIn ⟨i.val,by omega⟩)
    have secondDegree := degree _ (orderIn ⟨i.val+1,by omega⟩)
    have overlap := degree_intersection vertices colour c
      (orderFn ⟨i.val,by omega⟩) (orderFn ⟨i.val+1,by omega⟩)
    change 2*m-k+1 ≤ (common vertices colour c
      (orderFn ⟨i.val,by omega⟩) (orderFn ⟨i.val+1,by omega⟩)).length
    omega
  exact AnchorAllocation.closeOddFromStrongLists colour c inside orderFn orderFn (by omega)
    orderDistinct (fun i => ⟨i,rfl⟩) (fun i j => witnessFresh i _ (orderIn j))
    choices (fun _ => common_distinct _ _ _ _ _ verticesDistinct) enough
    (fun i x hx => common_transition vertices colour symmetric c _ _ x hx)
    (fun i x hx j => outside _ (orderIn j) x ((mem_common _ _ _ _ _ _).mp hx).1)
    (by rw [orderFirst]; exact exit) (by rw [orderLast]; exact enter) exactLength

#check close_single_path
#print axioms close_single_path

end Erdos556External.BoundedDefectReturn
