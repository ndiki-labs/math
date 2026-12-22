module
import all OddSmallPair
import all OddLowerCeiling
namespace Erdos556External.C37Stops
open Erdos556 OddFixedActualLayerStop188 OddCutBudgetArithmetic188 OddTwoCuts188
open OddSmallSelection (ceiling rate second)
set_option autoImplicit false
set_option maxHeartbeats 3000000
private theorem palette_sum {m : Nat} (colour : Erdos556.EdgeColouring (8*m+1))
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


theorem from_stops {m : Nat} (eq : m=18)
    (first : ∀ (colour : EdgeColouring (8*m+1)) (sym : ∀ x y, colour x y=colour y x)
      (c : Fin 3), ¬ MonochromaticCycle (2*m+1) colour →
        (total m+2)/3 ≤ edges (m:=m) colour sym c → Nonempty (Stop (m:=m) colour c))
    (medium : ∀ (colour : EdgeColouring (8*m+1)) (sym : ∀ x y, colour x y=colour y x)
      (c : Fin 3), ¬ MonochromaticCycle (2*m+1) colour →
        3459 ≤ edges (m:=m) colour sym c → Nonempty (Stop (m:=m) colour c)) :
    RamseyProperty (2*m+1) (8*m+1) := by
  classical
  intro colour sym
  by_contra absence
  obtain ⟨c,dense⟩ := DominantColourDensity.recruit_dominant_colour m colour sym
  have ranked : (total m+2)/3 ≤ edges (m:=m) colour sym c := by
    simpa only [edges,total,pow_two,Nat.mul_assoc] using dense
  obtain ⟨S⟩ := first colour sym c absence ranked
  have bound : edges (m:=m) colour sym c≤3523 := OddLower.lower_ceiling eq sym absence S
  obtain ⟨d,e,de,dc,ec⟩ := UniformOddTail.palette c
  have palette := palette_sum (m:=m) colour sym c d e dc.symm ec.symm de
  have finish (d e : Fin 3) (different : c ≠ d)
      (order : edges (m:=m) colour sym e ≤ edges (m:=m) colour sym d)
      (partition : edges (m:=m) colour sym c+edges (m:=m) colour sym d+edges (m:=m) colour sym e=total m) : False := by
    have counted : total m=10440 := by rw [eq];decide
    have need : 3459≤edges (m:=m) colour sym d := by omega
    obtain ⟨T⟩ := medium colour sym d absence need
    apply OddSmallSelection.impossible (by omega) (by omega) different sym absence S T
    unfold sumFloor
    omega
  by_cases order : edges (m:=m) colour sym e ≤ edges (m:=m) colour sym d
  · exact finish d e dc.symm order palette
  exact finish e d ec.symm (by omega) (by omega)

#print axioms from_stops
end Erdos556External.C37Stops
