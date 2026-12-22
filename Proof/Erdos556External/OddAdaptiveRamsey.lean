module
public meta import Lean.PrivateName
import all Erdos556External.OddAdaptiveDeparture
import all Erdos556External.OddAdaptiveRamp
import all Erdos556External.OddAdaptiveLayerProfile
import all Erdos556External.OddNucleusAtStop188
import all Erdos556External.OddSaturatedBudget188
import all Erdos556External.OddTwoCuts188
import Lean

/-! Christian Hissibini, private. The adaptive ramp, actual bipartite
layers, and two saturated cuts use the same colouring. The only
remaining argument at the root is the finite separating-size checker.
The root uses the separate 128 source revision. -/
namespace Erdos556External.OddAdaptiveRamsey

open Erdos556 RamseyC9 OddCutBudgetArithmetic188 OddTwoCuts188
open OddFixedActualLayerStop188 ActualBipartiteLayers
open ShortRemainderDensityTransfer BipartiteLayerTransport VariableInitialPaths VariableHereditaryCore
set_option autoImplicit false

macro "adaptiveRamseyFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddTwoCuts188 name.getId))

abbrev Departure (m : Nat) :=
  ∀ (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3), (¬MonochromaticCycle (2*m+1) colour) →
    Core m ((max 14 (m/8))-1) colour sym c → InitialData (m := m) colour c

theorem recruit_at_density {m threshold : Nat} (large : 111≤m) (departure : Departure m)
    (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (absence : ¬MonochromaticCycle (2*m+1) colour)
    (medium : OddFixedLayerGrowth188.medium m≤threshold)
    (gain : ceiling m (OddAdaptiveRamp.offset m-1) (8*m+1)<threshold)
    (density : threshold≤edges colour sym c) :
    ∃ S : Stop colour c,∃ cut : SaturatedCut colour sym c,
      cut.excess=(exterior S.sides).length-2*m ∧ 4*cut.excess≤m+3 ∧
      (∀ i,(S.sides i).length≤3*m+1) ∧ 2*m+1≤(exterior S.sides).length := by
  obtain ⟨K⟩ := OddAdaptiveRamp.recruit large colour sym c absence (gain.trans_le density)
  have init := departure colour sym c absence K
  obtain ⟨S⟩ := from_initial_profile (phaseOneAmount := 8) (by omega)
    (OddAdaptiveLayerProfile.grow_eight (by omega)) (OddAdaptiveLayerProfile.saturation (by omega))
    colour sym c absence (medium.trans density) init
  obtain ⟨side,outer⟩ := OddNucleusAtStop188.strong_shore_caps (by omega) colour sym c absence S
  have caps : ∀ i,(S.sides i).length≤3*m+1 := fun i => (side i).trans (by omega)
  have enough := S.enough
  unfold OddFixedLayerGrowth188.sharedTarget at enough
  obtain ⟨cut,same⟩ := OddSaturatedBudget188.from_actual_saturation (by omega) S.sides colour sym c
    absence S.distinct (by omega) S.independent S.paths (by have := S.room;omega)
    (Nat.le_refl _) caps (by omega) S.few
  have small := S.smallRest
  exact ⟨S,cut,same,by omega,caps,outer⟩

private theorem recruit {m : Nat} (large : 112≤m) (departure : Departure m)
    (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (absence : ¬MonochromaticCycle (2*m+1) colour)
    (density : secondFloor m≤edges colour sym c) :
    ∃ S : Stop colour c,∃ cut : SaturatedCut colour sym c,
      cut.excess=(exterior S.sides).length-2*m ∧ 4*cut.excess≤m+3 ∧
      (∀ i,(S.sides i).length≤3*m+1) ∧ 2*m+1≤(exterior S.sides).length :=
  recruit_at_density (by omega) departure colour sym c absence
    (old_medium_le_second m (by omega)) (by have h:=OddAdaptiveRamp.gain large;omega) density

theorem ramsey_of_departure {m : Nat} (large : 112≤m) (departure : Departure m) :
    RamseyProperty (2*m+1) (8*m+1) := by
  classical
  intro colour sym
  by_contra absence
  obtain ⟨blue,dominant⟩ := DominantColourDensity.recruit_dominant_colour m colour sym
  have firstDensity : (total m+2)/3≤edges colour sym blue := by
    simpa only [edges,total,pow_two,Nat.mul_assoc] using dominant
  obtain ⟨S,first,same,margin,side,outer⟩ := recruit large departure colour sym blue absence
    ((OddAdaptiveRamp.middle_le_dominant m (by omega)).trans firstDensity)
  have budget := first.budget
  have firstEdges : edges colour sym blue≤cap m ((exterior S.sides).length-2*m) := by rw [←same];omega
  have sharpened := first_ceiling (by omega : 6≤m) colour sym blue absence S side outer firstEdges
  obtain ⟨red,green,rg,rb,gb⟩ := UniformOddTail.palette blue
  have partition := (adaptiveRamseyFact% Erdos556External.OddTwoCuts188.total_of_palette)
    colour sym blue red green rb.symm gb.symm rg
  have finish (c d : Fin 3) (different : blue≠c)
      (ordered : edges colour sym d≤edges colour sym c)
      (all : edges colour sym blue+edges colour sym c+edges colour sym d=total m) : False := by
    have secondary := from_largest_and_middle (by omega : 6≤m) all ordered sharpened
    obtain ⟨_,last,_,extent,_,_⟩ := recruit large departure colour sym c absence secondary
    refine (adaptiveRamseyFact% Erdos556External.OddTwoCuts188.contradiction) (by omega) different first last
      (by omega) ?_
    unfold sumFloor
    omega
  by_cases ordered : edges colour sym green≤edges colour sym red
  · exact finish red green rb.symm ordered partition
  exact finish green red gb.symm (by omega) (by omega)

theorem ramsey_m {m : Nat} (large : 128≤m) (verified : AdaptiveTwoCutChecker.verify m=true) :
    RamseyProperty (2*m+1) (8*m+1) :=
  ramsey_of_departure (by omega) (OddAdaptiveDeparture.from_core large verified)

#print axioms ramsey_of_departure

theorem annexA_extension (n : Nat) (lower : 257≤n) (odd : n%2=1)
    (verified : AdaptiveTwoCutChecker.verify (n/2)=true) : AnnexA n (4*n-3) := by
  let m := n/2
  have exactLength : n=2*m+1 := by dsimp only [m];omega
  have large : 128≤m := by dsimp only [m];omega
  have exactOrder : 4*n-3=8*m+1 := by omega
  rw [exactOrder,exactLength]
  exact (annexA_iff_ramseyProperty (by omega)).mpr (ramsey_m large verified)

#print axioms ramsey_m
#print axioms annexA_extension

end Erdos556External.OddAdaptiveRamsey
