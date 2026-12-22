module
import all Erdos556External.FiveWitnessCleaning
import all Erdos556External.CleanedBluePalette
import all Erdos556External.NucleusRecruitment

/-! Private #556, Christian Hissibini. r85 IMPAIRS-NOYAUX-7M-4.
Recruit five witnesses and both actual nuclei, then close the exact cycle.
The particular consecutive-cycle Ramsey theorem, initial actual cut/paths
and GLOBAL blue stable bound remain explicit. No unconditional master claim.
-/
namespace Erdos556External.ActualLargeCutExclusion
open Erdos556 BipartiteLayerTransport ConsecutiveCycleRequirement
set_option autoImplicit false

theorem order_bound_under_consecutive_upper {m lower upperLength : Nat} (six : 6≤m)
    (ramseyUpper : Upper m)
    (sides : Bool → List (Fin (8*m+1))) (cutDistinct : (pool sides).Nodup)
    (colour : EdgeColouring (8*m+1)) (symmetric : ∀ x y,colour x y=colour y x) (blue : Fin 3)
    (independent : ∀ i,∀ a∈sides i,∀ b∈sides i,a≠b → colour a b≠blue)
    (paths : ExactPaths (fun x y => colour x y=blue) sides lower upperLength)
    (low : lower≤2*m-2) (high : 2*m-1≤upperLength)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour)
    (stableCap : ∀ xs : List (Fin (8*m+1)),xs.Nodup →
      (∀ x∈xs,∀ y∈xs,x≠y → colour x y≠blue) → xs.length≤4*m-4) :
    (pool sides).length<7*m-4 := by
  classical
  apply Nat.lt_of_not_ge
  intro large
  obtain ⟨W,clean,wDistinct,_,wOutside,cleanInfo,⟨side,slack⟩,noBlue⟩ :=
    FiveWitnessCleaning.recruit_five_clean_witnesses_with_margin six sides cutDistinct colour symmetric blue
      independent paths low high cycleFree large stableCap
  have threeColours : ∀ b : Fin 3,∃ c d : Fin 3,c≠d ∧ c≠b ∧ d≠b := by decide
  obtain ⟨c,d,cd,cb,db⟩ := threeColours blue
  have insidePool (i : Bool) (x : Fin (8*m+1)) (inside : x∈clean i) : x∈pool sides := by
    have old := (cleanInfo i).2.1 inside
    cases i
    · exact List.mem_append_left _ old
    · exact List.mem_append_right _ old
  have cleanApart : ∀ a∈clean side,∀ b∈clean (!side),a≠b := by
    intro a aIn b bIn
    have oldA := (cleanInfo side).2.1 aIn
    have oldB := (cleanInfo (!side)).2.1 bIn
    cases side
    · exact (List.nodup_append.mp cutDistinct).2.2 a oldA b oldB
    · exact Ne.symm ((List.nodup_append.mp cutDistinct).2.2 b oldB a oldA)
  have palettes (i) : ∀ x∈clean i,∀ y∈clean i,x≠y → colour x y=c ∨ colour x y=d := by
    intro x xIn y yIn different
    exact CleanedBluePalette.remaining_two_colours c d blue _ cd cb db
      (independent i x ((cleanInfo i).2.1 xIn) y ((cleanInfo i).2.1 yIn) different)
  have cycle := NucleusRecruitment.cycle_from_clean_sides_under_consecutive_upper six ramseyUpper
    (clean side) (clean (!side)) (cleanInfo side).1 (cleanInfo (!side)).1
    slack (cleanInfo (!side)).2.2 cleanApart colour symmetric c d (palettes side) (palettes (!side))
    W wDistinct (fun j => ⟨fun inside => wOutside j (insidePool side _ inside),
      fun inside => wOutside j (insidePool (!side) _ inside)⟩) (by
      intro j x inside
      apply CleanedBluePalette.remaining_two_colours c d blue _ cd cb db
      rcases inside with first | second
      · exact noBlue side j x first
      · exact noBlue (!side) j x second)
  exact cycleFree cycle

#check order_bound_under_consecutive_upper
#print axioms order_bound_under_consecutive_upper
end Erdos556External.ActualLargeCutExclusion
