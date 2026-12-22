module
public meta import Lean.PrivateName
import all Erdos556External.Odd188Ramsey
import all Erdos556External.ShortRemainderDensityTransfer
import Lean

/-! Christian Hissibini, private. This root uses the separate
fixed-ramp source revision with the guard 184 and strong shore bounds.
The first actual cut gives the improved density of the second colour. -/
namespace Erdos556External.OddShortRampRamsey

open Erdos556 RamseyC9 OddCutBudgetArithmetic188 OddTwoCuts188
open OddFixedActualLayerStop188 ActualBipartiteLayers
open ShortRemainderDensityTransfer BipartiteLayerTransport
set_option autoImplicit false

macro "shortRampFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddTwoCuts188 name.getId))

private theorem raised_below_dominant (m : Nat) (large : 184≤m) :
    secondFloor m≤(total m+2)/3 := by
  unfold secondFloor total
  omega

private theorem recruit {m : Nat} (large : 184≤m) (upper : m≤187)
    (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (absence : ¬MonochromaticCycle (2*m+1) colour)
    (density : secondFloor m≤edges colour sym c) :
    ∃ S : Stop colour c,∃ cut : SaturatedCut colour sym c,
      cut.excess=(exterior S.sides).length-2*m ∧ 4*cut.excess≤m+3 ∧
      (∀ i,(S.sides i).length≤3*m+1) ∧ 2*m+1≤(exterior S.sides).length := by
  obtain ⟨K⟩ := OddFixedRamp188.recruit large colour sym c absence
    ((second_exceeds_fixed_ramp m large).trans_le density)
  have init := Odd188Ramsey.departure large (by omega : m≤290) colour sym c absence K
  obtain ⟨S⟩ := from_initial large colour sym c absence
    ((old_medium_le_second m (by omega)).trans density) init
  obtain ⟨side,outer⟩ := OddNucleusAtStop188.strong_shore_caps (by omega) colour sym c absence S
  have caps : ∀ i,(S.sides i).length≤3*m+1 := fun i => (side i).trans (by omega)
  have enough := S.enough
  unfold OddFixedLayerGrowth188.sharedTarget at enough
  obtain ⟨cut,same⟩ := OddSaturatedBudget188.from_actual_saturation (by omega) S.sides colour sym c
    absence S.distinct (by omega) S.independent S.paths (by have := S.room;omega)
    (Nat.le_refl _) caps (by omega) S.few
  have small := S.smallRest
  exact ⟨S,cut,same,by omega,caps,outer⟩

theorem ramsey_m {m : Nat} (large : 184≤m) (upper : m≤187) :
    RamseyProperty (2*m+1) (8*m+1) := by
  classical
  intro colour sym
  by_contra absence
  obtain ⟨blue,dominant⟩ := DominantColourDensity.recruit_dominant_colour m colour sym
  have firstDensity : (total m+2)/3≤edges colour sym blue := by
    simpa only [edges,total,pow_two,Nat.mul_assoc] using dominant
  obtain ⟨S,first,same,margin,side,outer⟩ := recruit large upper colour sym blue absence
    ((raised_below_dominant m large).trans firstDensity)
  have budget := first.budget
  have firstEdges : edges colour sym blue≤cap m ((exterior S.sides).length-2*m) := by rw [←same];omega
  have sharpened := first_ceiling (by omega : 6≤m) colour sym blue absence S side outer firstEdges
  obtain ⟨red,green,rg,rb,gb⟩ := UniformOddTail.palette blue
  have partition := (shortRampFact% Erdos556External.OddTwoCuts188.total_of_palette)
    colour sym blue red green rb.symm gb.symm rg
  have finish (c d : Fin 3) (different : blue≠c)
      (ordered : edges colour sym d≤edges colour sym c)
      (all : edges colour sym blue+edges colour sym c+edges colour sym d=total m) : False := by
    have secondary := from_largest_and_middle (by omega : 6≤m) all ordered sharpened
    obtain ⟨_,last,_,extent,_,_⟩ := recruit large upper colour sym c absence secondary
    refine (shortRampFact% Erdos556External.OddTwoCuts188.contradiction) (by omega) different first last
      (by omega) ?_
    unfold sumFloor
    omega
  by_cases ordered : edges colour sym green≤edges colour sym red
  · exact finish red green rb.symm ordered partition
  exact finish green red gb.symm (by omega) (by omega)

theorem annexA_extension (n : Nat) (lower : 369≤n) (upper : n≤375) (odd : n%2=1) :
    AnnexA n (4*n-3) := by
  let m := n/2
  have exactLength : n=2*m+1 := by dsimp only [m];omega
  have large : 184≤m := by dsimp only [m];omega
  have small : m≤187 := by dsimp only [m];omega
  have exactOrder : 4*n-3=8*m+1 := by omega
  rw [exactOrder,exactLength]
  exact (annexA_iff_ramseyProperty (by omega)).mpr (ramsey_m large small)

theorem ramsey_extension (n : Nat) (lower : 369≤n) (upper : n≤375) (odd : n%2=1) :
    RamseyProperty n (4*n-3) :=
  (annexA_iff_ramseyProperty (by omega)).mp (annexA_extension n lower upper odd)

theorem least_order (n : Nat) (lower : 369≤n) (upper : n≤375) (odd : n%2=1) :
    ∃ r : Nat, IsCycleRamseyNumber n r ∧ r≤4*n-3 :=
  leastCycleRamseyOrder (ramsey_extension n lower upper odd)

#print axioms ramsey_extension
#print axioms least_order
#print axioms ramsey_m
#print axioms annexA_extension

end Erdos556External.OddShortRampRamsey
