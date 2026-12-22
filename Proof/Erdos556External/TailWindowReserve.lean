module
import all Erdos556.DistinctRepresentatives
import Mathlib.Data.List.FinRange

/-! Private #556, Christian Hissibini. The actual two-sided singleton
reservation used by the next windows. The opposite side is used first;
only the deficit is removed from the side of the future path. -/
namespace Erdos556External.TailWindowReserve
set_option autoImplicit false

theorem two_sided_singletons {α : Type} {b r : Nat} (side : Bool)
    (labels : Bool → Fin b → α) (injective : ∀ side,Function.Injective (labels side))
    (apart : ∀ side i j,labels side i≠labels (!side) j) (room : r≤2*b) :
    ∃ opposite nearby : List α,(opposite++nearby).Nodup ∧
      opposite.length=min r b ∧ nearby.length=r-b ∧ (opposite++nearby).length=r ∧
      (∀ x∈opposite,∃ i,x=labels (!side) i) ∧
      (∀ x∈nearby,∃ i,x=labels side i) := by
  let bank := fun s => List.ofFn (labels s)
  let opposite := (bank (!side)).take r
  let nearby := (bank side).take (r-b)
  have distinct : ∀ s,(bank s).Nodup := fun s => List.nodup_ofFn.mpr (injective s)
  have member {s : Bool} {x : α} (inside : x∈bank s) : ∃ i,x=labels s i := by
    obtain ⟨i,same⟩ := List.mem_ofFn.mp inside
    exact ⟨i,same.symm⟩
  have oppIn : ∀ x∈opposite,∃ i,x=labels (!side) i := by
    intro x hx
    exact member (List.mem_of_mem_take hx)
  have localIn : ∀ x∈nearby,∃ i,x=labels side i := by
    intro x hx
    exact member (List.mem_of_mem_take hx)
  have nd : (opposite++nearby).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨(distinct (!side)).take,(distinct side).take,?_⟩
    intro x hx y hy same
    obtain ⟨i,ei⟩ := localIn y hy
    obtain ⟨j,ej⟩ := oppIn x hx
    exact apart side i j (ei.symm.trans (same.symm.trans ej))
  have oppositeLength : opposite.length=min r b := by simp [opposite,bank]
  have localLength : nearby.length=r-b := by simp [nearby,bank];omega
  refine ⟨opposite,nearby,nd,oppositeLength,localLength,?_,oppIn,localIn⟩
  simp only [List.length_append,oppositeLength,localLength]
  omega

end Erdos556External.TailWindowReserve
