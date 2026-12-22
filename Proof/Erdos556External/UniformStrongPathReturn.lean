module
import all Erdos556External.BoundedDefectReturn

/-! Private #556, Christian Hissibini. A real attached path and actual
uniform codegrees on the full cut construct the return. No degree-based
replacement or arbitrary restriction of the anchor pool is used. -/
namespace Erdos556External.UniformStrongPathReturn
open Erdos556 CommonNeighbourPools

theorem cycle_from_path {N D k m : Nat} (two : 2 ≤ k)
    (exactLength : D+2*k=2*m+1)
    (vertices family : List (Fin N)) (verticesDistinct : vertices.Nodup)
    (familyDistinct : family.Nodup) (enoughFamily : k ≤ family.length)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (inside : OddWindows.Path (fun u v => colour u v=c) (D+1))
    (outside : ∀ w ∈ family,∀ x ∈ vertices,w ≠ x)
    (witnessFresh : ∀ i,∀ w ∈ family,inside.vertex i ≠ w)
    (codegrees : ∀ u ∈ family,∀ v ∈ family,u ≠ v → k+D ≤ (common vertices colour c u v).length)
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
    have different : orderFn ⟨i.val,by omega⟩ ≠ orderFn ⟨i.val+1,by omega⟩ := by
      intro equal
      have impossible : i.val=i.val+1 := congrArg (fun j : Fin k => j.val) (orderDistinct equal)
      omega
    have bound := codegrees _ (orderIn ⟨i.val,by omega⟩) _ (orderIn ⟨i.val+1,by omega⟩) different
    exact Nat.le_trans (by omega : 2*m-k+1 ≤ k+D) bound
  exact AnchorAllocation.closeOddFromStrongLists colour c inside orderFn orderFn (by omega)
    orderDistinct (fun i => ⟨i,rfl⟩) (fun i j => witnessFresh i _ (orderIn j))
    choices (fun _ => common_distinct _ _ _ _ _ verticesDistinct) enough
    (fun i x hx => common_transition vertices colour symmetric c _ _ x hx)
    (fun i x hx j => outside _ (orderIn j) x ((mem_common _ _ _ _ _ _).mp hx).1)
    (by rw [orderFirst]; exact exit) (by rw [orderLast]; exact enter) exactLength

#check cycle_from_path
#print axioms cycle_from_path
end Erdos556External.UniformStrongPathReturn
