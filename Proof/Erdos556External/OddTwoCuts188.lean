module
import all Erdos556External.OddCutBudgetArithmetic188
import all Erdos556External.OddCutDefect188
import all Erdos556External.DominantColourDensity
import all Erdos556External.UniformOddTail

/-! Christian Hissibini, private. The two-cut contradiction on the actual
colouring, conditional on the two real fixed-ramp recruitment contracts.
The second colour is selected only after applying the first cut's cap. -/
namespace Erdos556External.OddTwoCuts188

open Erdos556 OddCutGeometry188 OddCutOverlap188 OddCutBudgetArithmetic188
set_option autoImplicit false

noncomputable def edges {m : Nat} (colour : EdgeColouring (8*m+1))
    (symmetric : ∀ x y, colour x y = colour y x) (c : Fin 3) : Nat :=
  (RamseyC9.colourGraph colour symmetric c).edgeCount

structure SaturatedCut {m : Nat} (colour : EdgeColouring (8*m+1))
    (symmetric : ∀ x y, colour x y = colour y x) (c : Fin 3) where
  cut : Cut (8*m+1)
  excess : Nat
  outside : cut.outside.card = 2*m + excess
  leftCap : cut.left.card ≤ 3*m+1
  rightCap : cut.right.card ≤ 3*m+1
  budget : (cut.missing colour c).card + edges colour symmetric c ≤ cap m excess

private theorem total_of_palette {m : Nat} (colour : EdgeColouring (8*m+1))
    (symmetric : ∀ x y, colour x y = colour y x) (c d e : Fin 3)
    (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e) :
    edges colour symmetric c + edges colour symmetric d + edges colour symmetric e = total m := by
  let count := edges colour symmetric
  have partition := DominantColourDensity.actual_edge_partition colour symmetric
  have algebra : (8*m+1)*(8*m+1-1)=2*total m := by
    rw [show 8*m+1-1=8*m by omega]
    unfold total
    ring
  change 2*(count 0+count 1+count 2)=(8*m+1)*(8*m+1-1) at partition
  rw [algebra] at partition
  have options (x : Fin 3) : x=0 ∨ x=1 ∨ x=2 := by omega
  change count c+count d+count e=total m
  rcases options c with hc | hc | hc <;> rcases options d with hd | hd | hd <;>
    rcases options e with he | he | he <;> simp_all <;> omega

private theorem contradiction {m : Nat} (lower : 87≤m) {colour : EdgeColouring (8*m+1)}
    {symmetric : ∀ x y, colour x y = colour y x} {c d : Fin 3} (different : c ≠ d)
    (first : SaturatedCut colour symmetric c) (second : SaturatedCut colour symmetric d)
    (joint : first.excess + second.excess ≤ m)
    (sum : sumFloor m ≤ edges colour symmetric c + edges colour symmetric d) : False := by
  have firstOutside := first.outside
  have secondOutside := second.outside
  have overlap := actual_missing_lower first.cut second.cut colour symmetric different
    first.leftCap first.rightCap second.leftCap second.rightCap
    (by omega : 2*m≤first.cut.outside.card) (by omega : 2*m≤second.cut.outside.card)
  have same : 5*m-first.cut.outside.card-second.cut.outside.card =
      m-first.excess-second.excess := by omega
  rw [same] at overlap
  have upper := overlap_exceeds_defects m first.excess second.excess lower joint
  have budgets1 := first.budget
  have budgets2 := second.budget
  omega

/-- A consumer of the two true saturation results at the exact densities
of the r85 argument. A proof of the two recruitment contracts is still needed. -/
theorem ramsey_of_recruitment {m : Nat} (lower : 188≤m)
    (recruitFirst : ∀ (colour : EdgeColouring (8*m+1)) (sym : ∀ x y, colour x y=colour y x)
      (c : Fin 3), ¬ MonochromaticCycle (2*m+1) colour →
        (total m+2)/3 ≤ edges colour sym c →
          ∃ cut : SaturatedCut colour sym c, 25*cut.excess ≤ 3*m)
    (recruitSecond : ∀ (colour : EdgeColouring (8*m+1)) (sym : ∀ x y, colour x y=colour y x)
      (c : Fin 3), ¬ MonochromaticCycle (2*m+1) colour →
        (21*m^2-3*m+1)/2 ≤ edges colour sym c →
          ∃ cut : SaturatedCut colour sym c, 100*cut.excess ≤ 19*m) :
    RamseyProperty (2*m+1) (8*m+1) := by
  classical
  intro colour sym
  by_contra absence
  obtain ⟨c,dense⟩ := DominantColourDensity.recruit_dominant_colour m colour sym
  have ranked : (total m+2)/3 ≤ edges colour sym c := by
    simpa only [edges,total,pow_two,Nat.mul_assoc] using dense
  obtain ⟨first,firstExtent⟩ := recruitFirst colour sym c absence ranked
  have capFirst := first_colour_cap m first.excess (by omega) (by omega)
  have firstBudget := first.budget
  have firstEdges : edges colour sym c≤11*m^2+7*m := by omega
  obtain ⟨d,e,de,dc,ec⟩ := UniformOddTail.palette c
  have palette := total_of_palette colour sym c d e dc.symm ec.symm de
  have finish (d e : Fin 3) (different : c ≠ d)
      (order : edges colour sym e ≤ edges colour sym d)
      (partition : edges colour sym c+edges colour sym d+edges colour sym e=total m) : False := by
    have medium : (21*m^2-3*m+1)/2≤edges colour sym d := by unfold total at partition; omega
    obtain ⟨second,secondExtent⟩ := recruitSecond colour sym d absence medium
    apply contradiction (by omega) different first second (by omega)
    unfold sumFloor
    omega
  by_cases order : edges colour sym e ≤ edges colour sym d
  · exact finish d e dc.symm order palette
  exact finish e d ec.symm (by omega) (by omega)

private theorem medium_le_dominant (m : Nat) : ((21*m^2-3*m+1)/2)≤(total m+2)/3 := by
  unfold total
  omega

theorem ramsey_of_common_cuts {m : Nat} (large : 87≤m)
    (recruit : ∀ (colour : EdgeColouring (8*m+1)) (sym : ∀ x y, colour x y=colour y x)
      (c : Fin 3), ¬ MonochromaticCycle (2*m+1) colour →
      ((21*m^2-3*m+1)/2)≤edges colour sym c →
        ∃ cut : SaturatedCut colour sym c, 4*cut.excess≤m+3) :
    RamseyProperty (2*m+1) (8*m+1) := by
  classical
  intro colour sym
  by_contra absence
  obtain ⟨c,dense⟩ := DominantColourDensity.recruit_dominant_colour m colour sym
  have ranked : (total m+2)/3≤edges colour sym c := by simpa only [total,pow_two,edges,Nat.mul_assoc] using dense
  obtain ⟨first,extent1⟩ := recruit colour sym c absence ((medium_le_dominant m).trans ranked)
  have f := first_colour_cap m first.excess (by omega) (by omega)
  have budget := first.budget
  have firstEdges : edges colour sym c≤11*m^2+7*m := by omega
  obtain ⟨d,e,de,dc,ec⟩ := UniformOddTail.palette c
  have partition := total_of_palette
    colour sym c d e dc.symm ec.symm de
  have finish (d e : Fin 3) (different : c≠d)
      (order : edges colour sym e≤edges colour sym d)
      (partition : edges colour sym c+edges colour sym d+edges colour sym e=total m) : False := by
    have middle : ((21*m^2-3*m+1)/2)≤edges colour sym d := by unfold total at partition; omega
    obtain ⟨second,extent2⟩ := recruit colour sym d absence middle
    refine contradiction large different first second
      (by omega) ?_
    unfold sumFloor
    omega
  by_cases order : edges colour sym e≤edges colour sym d
  · exact finish d e dc.symm order partition
  exact finish e d ec.symm (by omega) (by omega)

#print axioms ramsey_of_common_cuts
#print axioms ramsey_of_recruitment

end Erdos556External.OddTwoCuts188
