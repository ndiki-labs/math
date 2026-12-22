module
import all Erdos556External.EvenTripleCut116
import all Erdos556External.SeparatorGeometry

/-! Christian Hissibini. Three distinct components of the real graph
after deletion recruit three nonempty anticomplete groups. -/
namespace Erdos556External.EvenThreeComponentCut116

open SimpleGraph
set_option autoImplicit false
universe u

open Erdos556 RamseyC9 EvenRelaxedCore116

/-- A small vertex cut in the actual core cannot leave three distinct components. -/
theorem no_three_components {k : Nat} (large : 116≤k)
    {colour : Erdos556.EdgeColouring (8*k-3)} {symmetric : ∀ x y,colour x y=colour y x} {blue : Fin 3}
    (absence : ¬MonochromaticCycle (2*k) colour) (H : Core k colour symmetric blue)
    (removed : Set ↥({v : Fin (8*k-3) | v∈H.vertices})) (few : removed.ncard≤26)
    (a b c : ((coreGraph H).induce removedᶜ).ConnectedComponent)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) : False := by
  classical
  let X := H.vertices.attach
  have once : X.Nodup := by
    apply List.Nodup.of_map (f := Subtype.val)
    simpa [X] using H.distinct
  obtain ⟨cut,size⟩ := SeparatorGeometry.recruit (coreGraph H) X once (fun x => List.mem_attach H.vertices x) removed a b c ab ac bc
  have cover := cut.cover.map Subtype.val
  simp only [List.map_append,X] at cover
  have original : H.vertices.attach.map
      (fun x : ↥({v : Fin (8*k-3) | v∈H.vertices}) => x.val)=H.vertices :=
    List.attach_map_subtype_val H.vertices
  rw [original] at cover
  let actual : EvenThreeGroups.Groups (colourGraph colour symmetric blue) H.vertices := {
    first := cut.first.map Subtype.val
    middle := cut.middle.map Subtype.val
    last := cut.last.map Subtype.val
    removed := cut.removed.map Subtype.val
    complete := cover
    first_nonempty := fun empty => cut.first_some (List.map_eq_nil_iff.1 empty)
    middle_nonempty := fun empty => cut.middle_some (List.map_eq_nil_iff.1 empty)
    last_nonempty := fun empty => cut.last_some (List.map_eq_nil_iff.1 empty)
    first_middle := by
      intro x xIn y yIn edge
      obtain ⟨v,vIn,rfl⟩ := List.mem_map.1 xIn
      obtain ⟨w,wIn,rfl⟩ := List.mem_map.1 yIn
      exact cut.first_middle v vIn w wIn edge
    first_last := by
      intro x xIn y yIn edge
      obtain ⟨v,vIn,rfl⟩ := List.mem_map.1 xIn
      obtain ⟨w,wIn,rfl⟩ := List.mem_map.1 yIn
      exact cut.first_last v vIn w wIn edge
    middle_last := by
      intro x xIn y yIn edge
      obtain ⟨v,vIn,rfl⟩ := List.mem_map.1 xIn
      obtain ⟨w,wIn,rfl⟩ := List.mem_map.1 yIn
      exact cut.middle_last v vIn w wIn edge }
  obtain ⟨ordered,unchanged,sorted⟩ := EvenThreeGroups.order_groups actual
  have small : ordered.removed.length≤26 := by
    rw [unchanged]
    simpa only [actual,List.length_map] using size.trans few
  exact EvenTripleCut116.ordered_groups_impossible large absence H ordered small sorted

#check no_three_components
#print axioms no_three_components

end Erdos556External.EvenThreeComponentCut116
