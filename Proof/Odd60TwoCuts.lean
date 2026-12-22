module
public meta import Lean.PrivateName
import all Odd60ActualLayerStop
import all Odd60SaturatedBudget
import all Odd60ShoreCaps
import all Odd60FirstCeiling
import all Odd60Overlap
import all Erdos556External.OddTwoCuts188

/-! Private, Christian Hissibini. The real graph argument for C121 and C123
from the sole remaining departure assumption, with the density-strengthened
two-cut overlap. -/
namespace Erdos556External.Odd60TwoCuts

open Erdos556 RamseyC9 OddCutBudgetArithmetic188 OddTwoCuts188
open OddFixedActualLayerStop188 ActualBipartiteLayers BipartiteLayerTransport
open Odd60LayerSchedule
set_option autoImplicit false

macro "checkedPalette%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddTwoCuts188 name.getId))

def secondFloor (m : Nat) : Nat := (21*m^2+2*m-22)/2

/-- The remaining graph obligation. The same departure argument is used
for each of the two recruited dense colours. -/
def Departure (m : Nat) : Prop :=
  ∀ (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle (2*m+1) colour →
    secondFloor m≤edges colour sym c →
    Odd62ActualLayerStop.InitialData (m:=m) colour c

private def StopFromDeparture (m floor : Nat) : Prop :=
  ∀ (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle (2*m+1) colour →
    floor≤edges colour sym c →
    Odd62ActualLayerStop.InitialData (m:=m) colour c → Nonempty (Stop colour c)

private theorem actual_cut {m : Nat} (lower : 60≤m)
    (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (absence : ¬MonochromaticCycle (2*m+1) colour) (S : Stop colour c) :
    ∃ cut : SaturatedCut colour sym c,
      cut.excess=(exterior S.sides).length-2*m ∧ 4*cut.excess≤m+3 ∧
        (∀ i,(S.sides i).length≤3*m+1) ∧ 2*m+1≤(exterior S.sides).length := by
  obtain ⟨side,outer⟩ := Odd60ShoreCaps.strong_shore_caps lower colour sym c absence S
  have sideCap : ∀ i,(S.sides i).length≤3*m+1 := fun i=>(side i).trans (by omega)
  have enough := S.enough
  unfold OddFixedLayerGrowth188.sharedTarget at enough
  obtain ⟨cut,same⟩ := Odd60SaturatedBudget.from_actual_saturation lower S.sides colour sym c
    absence S.distinct (by omega) S.independent S.paths (by have room:=S.room;omega)
    (Nat.le_refl _) sideCap (by omega) S.few
  have small := S.smallRest
  exact ⟨cut,same,by omega,sideCap,outer⟩

private theorem finish_overlap {m : Nat} (lower : 60≤m)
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
  have upper := Odd60Overlap.overlap_exceeds_defects m first.excess second.excess lower joint
  have budgets1 := first.budget
  have budgets2 := second.budget
  omega

private theorem ramsey_from_profiles {m : Nat} (lower : 60≤m) (upper : m≤61)
    (firstStop : StopFromDeparture m ((total m+2)/3))
    (secondStop : StopFromDeparture m (secondFloor m))
    (depart : Departure m) : RamseyProperty (2*m+1) (8*m+1) := by
  classical
  intro colour sym
  by_contra absence
  obtain ⟨blue,dominant⟩ := DominantColourDensity.recruit_dominant_colour m colour sym
  have density : (total m+2)/3≤edges colour sym blue := by
    simpa only [edges,total,pow_two,Nat.mul_assoc] using dominant
  have dominantEnough : secondFloor m≤(total m+2)/3 := by
    unfold secondFloor total
    omega
  obtain ⟨S⟩ := firstStop colour sym blue absence density
    (depart colour sym blue absence (dominantEnough.trans density))
  obtain ⟨first,same,extent,side,outer⟩ := actual_cut lower colour sym blue absence S
  have firstEdges : edges colour sym blue≤cap m ((exterior S.sides).length-2*m) := by
    rw [←same]
    exact (Nat.le_add_left _ _).trans first.budget
  have better : edges colour sym blue≤11*m^2+2*m+23 :=
    Odd60FirstCeiling.first_ceiling lower (by omega) colour sym blue absence
    S side outer firstEdges
  obtain ⟨red,green,rg,rb,gb⟩ := UniformOddTail.palette blue
  have partition := (checkedPalette% Erdos556External.OddTwoCuts188.total_of_palette)
    colour sym blue red green rb.symm gb.symm rg
  have finish (c d : Fin 3) (different : blue≠c)
      (ordered : edges colour sym d≤edges colour sym c)
      (all : edges colour sym blue+edges colour sym c+edges colour sym d=total m) : False := by
    have secondary : secondFloor m≤edges colour sym c := by
      unfold total at all
      unfold secondFloor
      omega
    obtain ⟨T⟩ := secondStop colour sym c absence secondary (depart colour sym c absence secondary)
    obtain ⟨last,_,lastExtent,_,_⟩ := actual_cut lower colour sym c absence T
    refine finish_overlap lower different first last (by omega) ?_
    unfold sumFloor
    omega
  by_cases ordered : edges colour sym green≤edges colour sym red
  · exact finish red green rb.symm ordered partition
  exact finish green red gb.symm (by omega) (by omega)

theorem ramsey121_from_departure (depart : Departure 60) : RamseyProperty 121 481 := by
  apply ramsey_from_profiles (m:=60) (by decide) (by decide) _ _ depart
  · exact Odd60ActualLayerStop.from_initial .c121First
  · exact Odd60ActualLayerStop.from_initial .c121Second

theorem ramsey123_from_departure (depart : Departure 61) : RamseyProperty 123 489 := by
  apply ramsey_from_profiles (m:=61) (by decide) (by decide) _ _ depart
  · exact Odd60ActualLayerStop.from_initial .c123First
  · exact Odd60ActualLayerStop.from_initial .c123Second

#print axioms ramsey121_from_departure
#print axioms ramsey123_from_departure

end Erdos556External.Odd60TwoCuts
