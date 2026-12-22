module
public meta import Lean.PrivateName
import all OddGeneralActualLayerStop
import all OddFlexibleSaturatedBudget
import all OddFlexibleShoreCaps
import all OddFlexibleTwoCuts
import all Odd26ShoreCaps
import all Odd26SaturatedBudget
import all Odd53Overlap
import all Odd53DominantCeiling
import all OddFlexibleOverlap
import all Erdos556External.OddTwoCuts188

/-! Private, Christian Hissibini. The two-cut graph argument
from the sole remaining departure assumption, with the density-strengthened
two-cut overlap. -/
namespace Erdos556External.Odd53TwoCuts

open Erdos556 RamseyC9 OddCutBudgetArithmetic188 OddTwoCuts188
open OddFixedActualLayerStop188 ActualBipartiteLayers BipartiteLayerTransport
open OddGeneralLayerSchedule
open OddCutGeometry188 OddCutDefect188
open SaturatedExterior ExteriorPartitionBudget
set_option autoImplicit false
set_option maxRecDepth 16384

macro "c53CheckedPalette%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddTwoCuts188 name.getId))

macro "c53ExistingCut%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `OddFlexibleTwoCuts name.getId))

def Departure : Prop :=
  ∀ (colour : Erdos556.EdgeColouring 209) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle 53 colour →
    7121≤edges (m:=26) colour sym c →
    Odd62ActualLayerStop.InitialData (m:=26) colour c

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

private theorem actual_cut {m : Nat} (lower : 26≤m) (fixed : m=26)
    (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (absence : ¬MonochromaticCycle (2*m+1) colour) (S : Stop colour c) :
    ∃ cut : SaturatedCut colour sym c,
      cut.excess=(exterior S.sides).length-2*m ∧ 4*cut.excess≤m+3 ∧
        (∀ i,(S.sides i).length≤3*m+1) ∧ 2*m+1≤(exterior S.sides).length ∧
        (cut.excess=1 → (cut.cut.missing colour c).card+edges colour sym c≤11*m^2+2*m+7) := by
  obtain ⟨side,outer⟩ := Odd26ShoreCaps.strong_shore_caps lower colour sym c absence S
  have sideCap : ∀ i,(S.sides i).length≤3*m+1 := fun i=>(side i).trans (by omega)
  have enough := S.enough
  unfold OddFixedLayerGrowth188.sharedTarget at enough
  obtain ⟨cut,same,shore⟩ := Odd26SaturatedBudget.from_actual_saturation lower S.sides colour sym c
    absence S.distinct (by omega) S.independent S.paths (by have room:=S.room;omega)
    (Nat.le_refl _) sideCap (by omega) S.few
  have small := S.smallRest
  refine ⟨cut,same,by omega,sideCap,outer,?_⟩
  intro single
  have outsideSize : (exterior S.sides).length=2*m+1 := by omega
  rw [shore]
  exact Odd53DominantCeiling.near_bound fixed colour sym c absence S sideCap outsideSize

private theorem finish_overlap {m : Nat} (fixed : m=26)
    {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x}
    {c d : Fin 3} (different : c≠d)
    (first : SaturatedCut colour sym c) (second : SaturatedCut colour sym d)
    (firstWidth : 4*first.excess≤m+3) (secondWidth : 4*second.excess≤m+3)
    (firstPositive : 1≤first.excess) (secondPositive : 1≤second.excess)
    (firstNear : first.excess=1 → (first.cut.missing colour c).card+edges colour sym c≤11*m^2+2*m+7)
    (sum : sumFloor m≤edges colour sym c+edges colour sym d) : False := by
  have firstOutside := first.outside
  have secondOutside := second.outside
  have overlap := OddCutOverlap188.actual_missing_lower first.cut second.cut colour sym different
    first.leftCap first.rightCap second.leftCap second.rightCap
    (by omega : 2*m≤first.cut.outside.card) (by omega : 2*m≤second.cut.outside.card)
  have same : 5*m-first.cut.outside.card-second.cut.outside.card =
      m-first.excess-second.excess := by omega
  rw [same] at overlap
  have budgets1 := first.budget
  have budgets2 := second.budget
  by_cases both : first.excess=1 ∧ second.excess=1
  · have strict : 11*m^2+2*m+7+cap m second.excess <
        (m-first.excess-second.excess)^2+sumFloor m := by
      rw [both.1,both.2,fixed]
      decide
    have better := firstNear both.1
    omega
  have away : first.excess≠1 ∨ second.excess≠1 := not_and_or.mp both
  have upper := Odd53Overlap.overlap_exceeds_defects m first.excess second.excess fixed
    (by omega) (by omega) firstPositive secondPositive away
  omega

theorem ramsey_from_profiles (firstStop : OddFlexibleTwoCuts.StopFromDeparture 26 7246)
    (secondStop : OddFlexibleTwoCuts.StopFromDeparture 26 7121)
    (depart : Departure) : RamseyProperty 53 209 := by
  classical
  let m := 26
  have fixed : m=26 := rfl
  have lower : 26≤m := by decide
  intro colour sym
  by_contra absence
  obtain ⟨blue,dominant⟩ := DominantColourDensity.recruit_dominant_colour m colour sym
  have density : 7246≤edges (m:=26) colour sym blue := by
    change 7246≤(colourGraph colour sym blue).edgeCount
    have value : (32*m*m+4*m+2)/3=7246 := by rw [fixed]
    rw [value] at dominant
    exact dominant
  have dominantEnough : 7121≤7246 := by decide
  obtain ⟨S⟩ := firstStop colour sym blue absence density
    (depart colour sym blue absence (dominantEnough.trans density))
  obtain ⟨first,same,extent,side,outer,firstNear⟩ := actual_cut lower fixed colour sym blue absence S
  have firstEdges : edges (m:=26) colour sym blue≤cap m ((exterior S.sides).length-2*m) := by
    rw [←same]
    exact (Nat.le_add_left _ _).trans first.budget
  have better : edges (m:=26) colour sym blue≤11*m^2+2*m+7 :=
    Odd53DominantCeiling.first_ceiling fixed colour sym blue absence
    S side outer firstEdges
  obtain ⟨red,green,rg,rb,gb⟩ := UniformOddTail.palette blue
  have partition : edges (m:=26) colour sym blue+edges (m:=26) colour sym red+
      edges (m:=26) colour sym green=total 26 :=
    palette_sum (m:=26) colour sym blue red green rb.symm gb.symm rg
  have finish (c d : Fin 3) (different : blue≠c)
      (ordered : edges (m:=26) colour sym d≤edges (m:=26) colour sym c)
      (all : edges (m:=26) colour sym blue+edges (m:=26) colour sym c+edges (m:=26) colour sym d=total 26) : False := by
    have ceilingValue : 11*m^2+2*m+7=7495 := by rw [fixed] <;> decide
    rw [ceilingValue] at better
    have totalValue : total 26=21736 := by decide
    rw [totalValue] at all
    have secondary : 7121≤edges (m:=26) colour sym c := by omega
    obtain ⟨T⟩ := secondStop colour sym c absence secondary (depart colour sym c absence secondary)
    obtain ⟨last,lastSame,lastExtent,_,lastOuter,_⟩ := actual_cut lower fixed colour sym c absence T
    refine finish_overlap fixed different first last extent lastExtent (by omega) (by omega) firstNear ?_
    change sumFloor 26≤edges (m:=26) colour sym blue+edges (m:=26) colour sym c
    have jointValue : sumFloor 26=14491 := by decide
    rw [jointValue]
    omega
  by_cases ordered : edges (m:=26) colour sym green≤edges (m:=26) colour sym red
  · exact finish red green rb.symm ordered partition
  exact finish green red gb.symm (by omega) (by omega)

def first : Profile :=
  ⟨26,7246,154,[120, 136, 147, 152, 153, 154],by decide +kernel,by decide,by decide,by decide +kernel⟩

def second : Profile :=
  ⟨26,7121,152,[119, 134, 144, 149, 151, 152],by decide +kernel,by decide,by decide,by decide +kernel⟩

theorem ramsey (depart : Departure) : RamseyProperty 53 209 :=
  ramsey_from_profiles (OddGeneralActualLayerStop.from_initial first)
    (OddGeneralActualLayerStop.from_initial second) depart

#print axioms ramsey_from_profiles
#print axioms ramsey
end Erdos556External.Odd53TwoCuts
