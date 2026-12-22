module
public meta import Lean.PrivateName
import all Odd67Cuts
import all Odd67Departure
import all Odd67CutNumbers
import all Odd67LayerStop
import all Odd67ShoreCaps
import all Odd67SaturatedBudget
import all Odd67FirstCeiling
import all Odd67Overlap
import all Erdos556External.OddTwoCuts188

/-! Christian Hissibini, private. Both dense colours enter the same
variable ramp and their actual saturated cuts contradict the overlap
budget. The head connectivity remains an explicit premise here. -/
namespace Erdos556External.Odd67Ramsey

open Erdos556 RamseyC9 OddCutBudgetArithmetic188 OddTwoCuts188
open OddFixedActualLayerStop188 ActualBipartiteLayers BipartiteLayerTransport
open SimpleGraph
set_option autoImplicit false

macro "c153HeadPaletteFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddTwoCuts188 name.getId))

def HeadConnectivity (m : Nat) : Prop :=
  ∀ (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle (2*m+1) colour →
    ∀ (K : Odd67Cuts.Core (colourGraph colour sym c)), K.vertices.length<Odd67Cuts.middle m →
    ∀ D : Set {v : Fin (8*m+1) // v∈K.vertices}, D.ncard<30 →
    (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
      {v | v∈K.vertices}).induce Dᶜ).Connected

def secondFloor (m : Nat) : Nat := (21*m^2+2*m-22)/2

private theorem second_recruited {m first middle last : Nat}
    (partition : first+middle+last=total m) (middleLarger : last≤middle)
    (ceiling : first≤11*m^2+2*m+23) : secondFloor m≤middle := by
  unfold total at partition
  unfold secondFloor
  omega

set_option maxRecDepth 10240 in
set_option maxHeartbeats 2000000 in
private theorem below_second {m : Nat} (large : 67≤m) (upper : m≤69) :
    Odd67Cuts.cap m (8*m+1)<secondFloor m := by
  rw [←Odd67CutNumbers.fastCap_matches m (8*m+1) (by omega)]
  have fixed : m=67 ∨ m=68 ∨ m=69 := by omega
  rcases fixed with rfl | rfl | rfl <;> decide +kernel

private theorem second_below_dominant {m : Nat} (large : 67≤m) :
    secondFloor m≤(total m+2)/3 := by
  unfold secondFloor total
  omega

private theorem growth_floor {m : Nat} (large : 67≤m) :
    OddFixedLayerGrowth188.medium m+100≤secondFloor m := by
  unfold OddFixedLayerGrowth188.medium secondFloor
  have h : m≤m^2 := by cases m <;> simp_all [pow_succ, Nat.succ_mul]
  omega

private theorem recruit {m : Nat} (large : 67≤m) (upper : m≤69)
    (headChecked : HeadConnectivity m) (cuts : Odd67Cuts.CutCertificate m)
        (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (absence : ¬MonochromaticCycle (2*m+1) colour)
    (density : secondFloor m≤edges colour sym c) :
    ∃ S : Stop colour c, ∃ cut : SaturatedCut colour sym c,
      cut.excess=(exterior S.sides).length-2*m ∧ 4*cut.excess≤m+3 ∧
        (∀ i,(S.sides i).length≤3*m+1) ∧ 2*m+1≤(exterior S.sides).length := by
  obtain ⟨K⟩ := Odd67Cuts.recruit (by omega) colour sym c absence
    ((below_second large upper).trans_le density)
  have init : VariableInitialPaths.InitialData (m := m) colour c :=
    Odd67Departure.from_core large upper colour sym c absence K cuts (headChecked colour sym c absence K)
  obtain ⟨S⟩ := Odd67LayerStop.from_initial_profile (phaseOneAmount := 7) (by omega)
    (Odd67LayerProfile.grow_seven large upper) (Odd67LayerProfile.saturation (by omega))
    colour sym c absence ((growth_floor (by omega)).trans density) init
  obtain ⟨side,outer⟩ := Odd67ShoreCaps.strong_shore_caps (by omega) colour sym c absence S
  have sideCap : ∀ i,(S.sides i).length≤3*m+1 := fun i=>(side i).trans (by omega)
  have enough := S.enough
  unfold OddFixedLayerGrowth188.sharedTarget at enough
  obtain ⟨cut,same⟩ := Odd67SaturatedBudget.from_actual_saturation (by omega) S.sides colour sym c
    absence S.distinct (by omega) S.independent S.paths (by have room:=S.room;omega)
    (Nat.le_refl _) sideCap (by omega) S.few
  have small := S.smallRest
  exact ⟨S,cut,same,by omega,sideCap,outer⟩

private theorem overlap_contradiction {m : Nat} (large : 67≤m)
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
  have upper := Odd67Overlap.overlap_exceeds_defects m first.excess second.excess (by omega) joint
  have budgets1 := first.budget
  have budgets2 := second.budget
  omega

theorem ramsey_m {m : Nat} (large : 67≤m) (upper : m≤69)
    (headChecked : HeadConnectivity m) (cuts : Odd67Cuts.CutCertificate m)
        : RamseyProperty (2*m+1) (8*m+1) := by
  classical
  intro colour sym
  by_contra absence
  obtain ⟨blue,dominant⟩ := DominantColourDensity.recruit_dominant_colour m colour sym
  have density : (total m+2)/3≤edges colour sym blue := by
    simpa only [edges,total,pow_two,Nat.mul_assoc] using dominant
  obtain ⟨S,first,same,extent,side,outer⟩ := recruit large upper headChecked cuts
    colour sym blue absence ((second_below_dominant (by omega)).trans density)
  have firstEdges : edges colour sym blue≤cap m ((exterior S.sides).length-2*m) := by
    rw [←same]
    exact (Nat.le_add_left _ _).trans first.budget
  have better := Odd67FirstCeiling.first_ceiling (by omega) (by omega) colour sym blue absence
    S side outer firstEdges
  obtain ⟨red,green,rg,rb,gb⟩ := UniformOddTail.palette blue
  have partition := (c153HeadPaletteFact% Erdos556External.OddTwoCuts188.total_of_palette)
    colour sym blue red green rb.symm gb.symm rg
  have finish (c d : Fin 3) (different : blue≠c)
      (ordered : edges colour sym d≤edges colour sym c)
      (all : edges colour sym blue+edges colour sym c+edges colour sym d=total m) : False := by
    have secondary := second_recruited all ordered better
    obtain ⟨_,last,_,lastExtent,_,_⟩ :=
      recruit large upper headChecked cuts colour sym c absence secondary
    refine overlap_contradiction (by omega) different first last (by omega) ?_
    unfold sumFloor
    omega
  by_cases ordered : edges colour sym green≤edges colour sym red
  · exact finish red green rb.symm ordered partition
  exact finish green red gb.symm (by omega) (by omega)

theorem annexA_extension {m : Nat} (lower : 67≤m) (upper : m≤69)
    (headChecked : HeadConnectivity m) (cuts : Odd67Cuts.CutCertificate m)
 : AnnexA (2*m+1) (8*m+1) := by
  exact (annexA_iff_ramseyProperty (by omega)).mpr
    (ramsey_m lower upper headChecked cuts)

#print axioms ramsey_m
#print axioms annexA_extension

end Erdos556External.Odd67Ramsey
