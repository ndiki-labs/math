module
public meta import Lean.PrivateName
import all Erdos556External.OddAdjustedRamp72Cuts
import all Erdos556External.OddAdjustedRamp72LateDeparture
import all Erdos556External.OddAdjustedRamp72CutNumbers
import all Erdos556External.OddSharedRamp72LayerStop
import all Erdos556External.OddSharedRamp72ShoreCaps
import all Erdos556External.OddSharedRamp72SaturatedBudget
import all Erdos556External.OddSharedRamp72FirstCeiling
import all Erdos556External.OddSharedRamp72Overlap
import all Erdos556External.OddTwoCuts188

/-! Christian Hissibini, private. Both dense colours enter the same
variable ramp and their actual saturated cuts contradict the overlap
budget. The head connectivity remains an explicit premise here. -/
namespace Erdos556External.OddAdjustedRamp72Ramsey

open Erdos556 RamseyC9 OddCutBudgetArithmetic188 OddTwoCuts188
open OddFixedActualLayerStop188 ActualBipartiteLayers BipartiteLayerTransport
open SimpleGraph
set_option autoImplicit false

macro "c153HeadPaletteFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddTwoCuts188 name.getId))

def HeadConnectivity (m : Nat) : Prop :=
  ∀ (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle (2*m+1) colour →
    ∀ (K : OddAdjustedRamp72Cuts.Core (colourGraph colour sym c)), K.vertices.length<OddAdjustedRamp72Cuts.middle m →
    ∀ D : Set {v : Fin (8*m+1) // v∈K.vertices}, D.ncard<30 →
    (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
      {v | v∈K.vertices}).induce Dᶜ).Connected

set_option maxRecDepth 10240 in
set_option maxHeartbeats 2000000 in
private theorem below_second {m : Nat} (large : 72≤m) (upper : m≤74) :
    OddAdjustedRamp72Cuts.cap m (8*m+1)<LowDeficitFirstColour.secondFloor m := by
  rw [←OddAdjustedRamp72CutNumbers.fastCap_matches m (8*m+1) (by omega)]
  have fixed : m=72 ∨ m=73 ∨ m=74 := by omega
  rcases fixed with rfl | rfl | rfl <;> decide +kernel

private theorem second_below_dominant {m : Nat} (large : 72≤m) :
    LowDeficitFirstColour.secondFloor m≤(total m+2)/3 := by
  unfold LowDeficitFirstColour.secondFloor total
  omega

private theorem growth_floor {m : Nat} (large : 72≤m) :
    OddFixedLayerGrowth188.medium m≤LowDeficitFirstColour.secondFloor m := by
  unfold OddFixedLayerGrowth188.medium LowDeficitFirstColour.secondFloor
  omega

private theorem recruit {m : Nat} (large : 72≤m) (upper : m≤74)
    (headChecked : HeadConnectivity m) (cuts : OddAdjustedRamp72Cuts.CutCertificate m)
    (three : OddShortRamp72LateAdvance.verify m 3=true)
    (four : OddShortRamp72LateAdvance.verify m 4=true)
    (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (absence : ¬MonochromaticCycle (2*m+1) colour)
    (density : LowDeficitFirstColour.secondFloor m≤edges colour sym c) :
    ∃ S : Stop colour c, ∃ cut : SaturatedCut colour sym c,
      cut.excess=(exterior S.sides).length-2*m ∧ 4*cut.excess≤m+3 ∧
        (∀ i,(S.sides i).length≤3*m+1) ∧ 2*m+1≤(exterior S.sides).length := by
  obtain ⟨K⟩ := OddAdjustedRamp72Cuts.recruit (by omega) colour sym c absence
    ((below_second large upper).trans_le density)
  have init : VariableInitialPaths.InitialData (m := m) colour c := by
    by_cases head : K.vertices.length<OddAdjustedRamp72Cuts.middle m
    · exact OddAdjustedRamp72LateDeparture.from_connected_head (by omega) colour sym c absence K head
        (headChecked colour sym c absence K head) three
    exact OddAdjustedRamp72LateDeparture.from_core (by omega) colour sym c absence K (by omega) cuts three four
  obtain ⟨S⟩ := OddSharedRamp72LayerStop.from_initial_profile (phaseOneAmount := 7) (by omega)
    (OddSharedRamp72LayerProfile.grow_seven (by omega) (by omega)) (OddSharedRamp72LayerProfile.saturation (by omega))
    colour sym c absence ((growth_floor (by omega)).trans density) init
  obtain ⟨side,outer⟩ := OddSharedRamp72ShoreCaps.strong_shore_caps (by omega) colour sym c absence S
  have sideCap : ∀ i,(S.sides i).length≤3*m+1 := fun i=>(side i).trans (by omega)
  have enough := S.enough
  unfold OddFixedLayerGrowth188.sharedTarget at enough
  obtain ⟨cut,same⟩ := OddSharedRamp72SaturatedBudget.from_actual_saturation (by omega) S.sides colour sym c
    absence S.distinct (by omega) S.independent S.paths (by have room:=S.room;omega)
    (Nat.le_refl _) sideCap (by omega) S.few
  have small := S.smallRest
  exact ⟨S,cut,same,by omega,sideCap,outer⟩

private theorem overlap_contradiction {m : Nat} (large : 72≤m)
    {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x}
    {c d : Fin 3} (different : c≠d)
    (first : SaturatedCut colour sym c) (second : SaturatedCut colour sym d)
    (joint : first.excess+second.excess≤m)
    (sum : sumFloor m≤edges colour sym c+edges colour sym d) : False := by
  have firstOutside := first.outside
  have secondOutside := second.outside
  have overlap := OddCutOverlap188.actual_missing_lower first.cut second.cut colour sym different
    first.leftCap first.rightCap second.leftCap second.rightCap
    (by omega : 2*m≤first.cut.outside.card) (by omega : 2*m≤second.cut.outside.card)
  have same : 5*m-first.cut.outside.card-second.cut.outside.card =
      m-first.excess-second.excess := by omega
  rw [same] at overlap
  have upper := OddSharedRamp72Overlap.overlap_exceeds_defects m first.excess second.excess (by omega) joint
  have budgets1 := first.budget
  have budgets2 := second.budget
  omega

theorem ramsey_m {m : Nat} (large : 72≤m) (upper : m≤74)
    (headChecked : HeadConnectivity m) (cuts : OddAdjustedRamp72Cuts.CutCertificate m)
    (three : OddShortRamp72LateAdvance.verify m 3=true)
    (four : OddShortRamp72LateAdvance.verify m 4=true)
    : RamseyProperty (2*m+1) (8*m+1) := by
  classical
  intro colour sym
  by_contra absence
  obtain ⟨blue,dominant⟩ := DominantColourDensity.recruit_dominant_colour m colour sym
  have density : (total m+2)/3≤edges colour sym blue := by
    simpa only [edges,total,pow_two,Nat.mul_assoc] using dominant
  obtain ⟨S,first,same,extent,side,outer⟩ := recruit large upper headChecked cuts three four
    colour sym blue absence ((second_below_dominant (by omega)).trans density)
  have firstEdges : edges colour sym blue≤cap m ((exterior S.sides).length-2*m) := by
    rw [←same]
    exact (Nat.le_add_left _ _).trans first.budget
  have better := OddSharedRamp72FirstCeiling.first_ceiling (by omega) (by omega) colour sym blue absence
    S side outer firstEdges
  obtain ⟨red,green,rg,rb,gb⟩ := UniformOddTail.palette blue
  have partition := (c153HeadPaletteFact% Erdos556External.OddTwoCuts188.total_of_palette)
    colour sym blue red green rb.symm gb.symm rg
  have finish (c d : Fin 3) (different : blue≠c)
      (ordered : edges colour sym d≤edges colour sym c)
      (all : edges colour sym blue+edges colour sym c+edges colour sym d=total m) : False := by
    have secondary := LowDeficitFirstColour.from_largest_and_middle all ordered better
    obtain ⟨_,last,_,lastExtent,_,_⟩ :=
      recruit large upper headChecked cuts three four colour sym c absence secondary
    refine overlap_contradiction (by omega) different first last (by omega) ?_
    unfold sumFloor
    omega
  by_cases ordered : edges colour sym green≤edges colour sym red
  · exact finish red green rb.symm ordered partition
  exact finish green red gb.symm (by omega) (by omega)

theorem annexA_extension {m : Nat} (lower : 72≤m) (upper : m≤74)
    (headChecked : HeadConnectivity m) (cuts : OddAdjustedRamp72Cuts.CutCertificate m)
    (three : OddShortRamp72LateAdvance.verify m 3=true)
    (four : OddShortRamp72LateAdvance.verify m 4=true) : AnnexA (2*m+1) (8*m+1) := by
  exact (annexA_iff_ramseyProperty (by omega)).mpr
    (ramsey_m lower upper headChecked cuts three four)

#print axioms ramsey_m
#print axioms annexA_extension

end Erdos556External.OddAdjustedRamp72Ramsey
