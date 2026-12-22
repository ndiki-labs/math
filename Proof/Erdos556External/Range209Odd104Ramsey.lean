module
public meta import Lean.PrivateName
import all Erdos556External.Range209Odd104Departure
import all Erdos556External.Odd104Ramp
import all Erdos556External.OddAdaptiveLayerProfile
import all Erdos556External.OddNucleusAtStop188
import all Erdos556External.OddSaturatedBudget188
import all Erdos556External.OddTwoCuts188

/-! Christian Hissibini, private. The whole two-colour contradiction
between m=104 and 110. The only numerical premises exposed at this
root are the two sound finite separator checks. -/
namespace Erdos556External.Range209Odd104Ramsey

open Erdos556 RamseyC9 OddCutBudgetArithmetic188 OddTwoCuts188
open OddFixedActualLayerStop188 ActualBipartiteLayers BipartiteLayerTransport
set_option autoImplicit false

macro "odd104Fact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddTwoCuts188 name.getId))

private theorem recruit {m : Nat} (large : 104≤m) (upper : m≤110)
    (two : Odd104TwoCutCertificate.verify m=true) (three : Range209Odd104TripleCertificate.verify m=true)
    (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (absence : ¬MonochromaticCycle (2*m+1) colour)
    (density : LowDeficitFirstColour.secondFloor m≤edges colour sym c) :
    ∃ S : Stop colour c,∃ cut : SaturatedCut colour sym c,
      cut.excess=(exterior S.sides).length-2*m ∧ 4*cut.excess≤m+3 ∧
        (∀ i,(S.sides i).length≤3*m+1) ∧ 2*m+1≤(exterior S.sides).length := by
  obtain ⟨K⟩ := Odd104Ramp.recruit large colour sym c absence
    ((Odd104Ramp.terminal large upper).trans_le density)
  have init := Range209Odd104Departure.from_core large upper two three colour sym c absence K
  obtain ⟨S⟩ := from_initial_profile (phaseOneAmount := 8) (by omega)
    (OddAdaptiveLayerProfile.grow_eight (by omega)) (OddAdaptiveLayerProfile.saturation (by omega))
    colour sym c absence ((Odd104Ramp.layer_floor large).trans density) init
  obtain ⟨side,outer⟩ := OddNucleusAtStop188.strong_shore_caps (by omega) colour sym c absence S
  have sideCap : ∀ i,(S.sides i).length≤3*m+1 := fun i=>(side i).trans (by omega)
  have enough := S.enough
  unfold OddFixedLayerGrowth188.sharedTarget at enough
  obtain ⟨cut,same⟩ := OddSaturatedBudget188.from_actual_saturation (by omega) S.sides colour sym c
    absence S.distinct (by omega) S.independent S.paths (by have room:=S.room;omega)
    (Nat.le_refl _) sideCap (by omega) S.few
  have small := S.smallRest
  exact ⟨S,cut,same,by omega,sideCap,outer⟩

theorem ramsey_m {m : Nat} (large : 104≤m) (upper : m≤110)
    (two : Odd104TwoCutCertificate.verify m=true) (three : Range209Odd104TripleCertificate.verify m=true) :
    RamseyProperty (2*m+1) (8*m+1) := by
  classical
  intro colour sym
  by_contra absence
  obtain ⟨blue,dominant⟩ := DominantColourDensity.recruit_dominant_colour m colour sym
  have density : (total m+2)/3≤edges colour sym blue := by
    simpa only [edges,total,pow_two,Nat.mul_assoc] using dominant
  obtain ⟨S,first,same,extent,side,outer⟩ := recruit large upper two three colour sym blue absence
    ((Odd104Ramp.below_dominant large).trans density)
  have firstEdges : edges colour sym blue≤cap m ((exterior S.sides).length-2*m) := by
    rw [←same]
    exact (Nat.le_add_left _ _).trans first.budget
  have better := LowDeficitFirstColour.first_ceiling (by omega) (by omega) colour sym blue absence S side outer firstEdges
  obtain ⟨red,green,rg,rb,gb⟩ := UniformOddTail.palette blue
  have partition := (odd104Fact% Erdos556External.OddTwoCuts188.total_of_palette)
    colour sym blue red green rb.symm gb.symm rg
  have finish (c d : Fin 3) (different : blue≠c)
      (ordered : edges colour sym d≤edges colour sym c)
      (all : edges colour sym blue+edges colour sym c+edges colour sym d=total m) : False := by
    have secondary := LowDeficitFirstColour.from_largest_and_middle all ordered better
    obtain ⟨_,last,_,lastExtent,_,_⟩ := recruit large upper two three colour sym c absence secondary
    refine (odd104Fact% Erdos556External.OddTwoCuts188.contradiction) (by omega) different first last (by omega) ?_
    unfold sumFloor
    omega
  by_cases ordered : edges colour sym green≤edges colour sym red
  · exact finish red green rb.symm ordered partition
  exact finish green red gb.symm (by omega) (by omega)

theorem annexA_extension (n : Nat) (lower : 209≤n) (upper : n≤221) (odd : n%2=1)
    (two : Odd104TwoCutCertificate.verify (n/2)=true)
    (three : Range209Odd104TripleCertificate.verify (n/2)=true) : AnnexA n (4*n-3) := by
  let m := n/2
  have exactLength : n=2*m+1 := by dsimp only [m];omega
  have order : 4*n-3=8*m+1 := by omega
  have large : 104≤m := by dsimp only [m];omega
  have small : m≤110 := by dsimp only [m];omega
  rw [order,exactLength]
  exact (annexA_iff_ramseyProperty (by omega)).mpr (ramsey_m large small two three)

#print axioms ramsey_m
#print axioms annexA_extension

end Erdos556External.Range209Odd104Ramsey
