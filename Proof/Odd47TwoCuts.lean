module
public meta import Lean.PrivateName
import all OddGeneralActualLayerStop
import all OddFlexibleSaturatedBudget
import all OddFlexibleShoreCaps
import all OddFlexibleTwoCuts
import all Odd23ShoreCaps
import all Odd23SaturatedBudget
import all C47TwoCutNumbers
import all Odd47DominantCeiling
import all OddFlexibleOverlap
import all Erdos556External.OddTwoCuts188

/-! Private, Christian Hissibini. The two-cut graph argument
from the sole remaining departure assumption, with the density-strengthened
two-cut overlap. -/
namespace Erdos556External.Odd47TwoCuts

open Erdos556 RamseyC9 OddCutBudgetArithmetic188 OddTwoCuts188
open OddFixedActualLayerStop188 ActualBipartiteLayers BipartiteLayerTransport
open OddGeneralLayerSchedule
open OddCutGeometry188 OddCutDefect188
open SaturatedExterior ExteriorPartitionBudget
set_option autoImplicit false
set_option maxRecDepth 16384

macro "c47CheckedPalette%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddTwoCuts188 name.getId))

macro "c47ExistingCut%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `OddFlexibleTwoCuts name.getId))

def Departure : Prop :=
  ∀ (colour : Erdos556.EdgeColouring 185) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle 47 colour →
    5574≤edges (m:=23) colour sym c →
    Odd62ActualLayerStop.InitialData (m:=23) colour c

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

private theorem actual_cut {m : Nat} (lower : 23≤m) (fixed : m=23)
    (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (absence : ¬MonochromaticCycle (2*m+1) colour) (S : Stop colour c) :
    ∃ cut : SaturatedCut colour sym c,
      cut.excess=(exterior S.sides).length-2*m ∧ 4*cut.excess≤m+3 ∧
        (∀ i,(S.sides i).length≤3*m+1) ∧ 2*m+1≤(exterior S.sides).length ∧
        (cut.excess=1 → (cut.cut.missing colour c).card+edges colour sym c≤11*m^2+2*m+7) := by
  obtain ⟨side,outer⟩ := Odd23ShoreCaps.strong_shore_caps lower colour sym c absence S
  have sideCap : ∀ i,(S.sides i).length≤3*m+1 := fun i=>(side i).trans (by omega)
  have enough := S.enough
  unfold OddFixedLayerGrowth188.sharedTarget at enough
  obtain ⟨cut,same,shore⟩ := Odd23SaturatedBudget.from_actual_saturation lower S.sides colour sym c
    absence S.distinct (by omega) S.independent S.paths (by have room:=S.room;omega)
    (Nat.le_refl _) sideCap (by omega) S.few
  have small := S.smallRest
  refine ⟨cut,same,by omega,sideCap,outer,?_⟩
  intro single
  have outsideSize : (exterior S.sides).length=2*m+1 := by omega
  rw [shore]
  exact Odd47DominantCeiling.near_bound fixed colour sym c absence S sideCap outsideSize

private theorem finish_overlap {m : Nat} (fixed : m=23)
    {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x}
    {c d : Fin 3} (different : c≠d)
    (first : SaturatedCut colour sym c) (second : SaturatedCut colour sym d)
    (firstWidth : 4*first.excess≤m+3) (secondWidth : 4*second.excess≤m+3)
    (firstPositive : 1≤first.excess) (secondPositive : 1≤second.excess)
    (firstNear : first.excess=1 → (first.cut.missing colour c).card+edges colour sym c≤11*m^2+2*m+7)
    (secondNear : second.excess=1 → (second.cut.missing colour d).card+edges colour sym d≤11*m^2+2*m+7)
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
  subst m
  have upper := C47TwoCutNumbers.overlap firstPositive secondPositive
    (by omega : first.excess≤6) (by omega : second.excess≤6)
    budgets1 budgets2 firstNear secondNear
  omega

theorem ramsey_from_profiles (firstStop : OddFlexibleTwoCuts.StopFromDeparture 23 5674)
    (secondStop : OddFlexibleTwoCuts.StopFromDeparture 23 5574)
    (depart : Departure) : RamseyProperty 47 185 := by
  classical
  let m := 23
  have fixed : m=23 := rfl
  have lower : 23≤m := by decide
  intro colour sym
  by_contra absence
  obtain ⟨blue,dominant⟩ := DominantColourDensity.recruit_dominant_colour m colour sym
  have density : 5674≤edges (m:=23) colour sym blue := by
    change 5674≤(colourGraph colour sym blue).edgeCount
    have value : (32*m*m+4*m+2)/3=5674 := by rw [fixed]
    rw [value] at dominant
    exact dominant
  have dominantEnough : 5574≤5674 := by decide
  obtain ⟨S⟩ := firstStop colour sym blue absence density
    (depart colour sym blue absence (dominantEnough.trans density))
  obtain ⟨first,same,extent,side,outer,firstNear⟩ := actual_cut lower fixed colour sym blue absence S
  have firstEdges : edges (m:=23) colour sym blue≤cap m ((exterior S.sides).length-2*m) := by
    rw [←same]
    exact (Nat.le_add_left _ _).trans first.budget
  have better : edges (m:=23) colour sym blue≤11*m^2+2*m+7 :=
    Odd47DominantCeiling.first_ceiling fixed colour sym blue absence
    S side outer firstEdges
  obtain ⟨red,green,rg,rb,gb⟩ := UniformOddTail.palette blue
  have partition : edges (m:=23) colour sym blue+edges (m:=23) colour sym red+
      edges (m:=23) colour sym green=total 23 :=
    palette_sum (m:=23) colour sym blue red green rb.symm gb.symm rg
  have finish (c d : Fin 3) (different : blue≠c)
      (ordered : edges (m:=23) colour sym d≤edges (m:=23) colour sym c)
      (all : edges (m:=23) colour sym blue+edges (m:=23) colour sym c+edges (m:=23) colour sym d=total 23) : False := by
    have ceilingValue : 11*m^2+2*m+7=5872 := by rw [fixed] <;> decide
    rw [ceilingValue] at better
    have totalValue : total 23=17020 := by decide
    rw [totalValue] at all
    have secondary : 5574≤edges (m:=23) colour sym c := by omega
    obtain ⟨T⟩ := secondStop colour sym c absence secondary (depart colour sym c absence secondary)
    obtain ⟨last,lastSame,lastExtent,_,lastOuter,lastNear⟩ := actual_cut lower fixed colour sym c absence T
    refine finish_overlap fixed different first last extent lastExtent (by omega) (by omega) firstNear lastNear ?_
    change sumFloor 23≤edges (m:=23) colour sym blue+edges (m:=23) colour sym c
    have jointValue : sumFloor 23=11347 := by decide
    rw [jointValue]
    omega
  by_cases ordered : edges (m:=23) colour sym green≤edges (m:=23) colour sym red
  · exact finish red green rb.symm ordered partition
  exact finish green red gb.symm (by omega) (by omega)

def first : Profile :=
  ⟨23,5674,136,[106, 120, 130, 134, 135, 136],by decide +kernel,by decide,by decide,by decide +kernel⟩

def second : Profile :=
  ⟨23,5574,134,[105, 118, 127, 132, 134],by decide +kernel,by decide,by decide,by decide +kernel⟩

theorem ramsey (depart : Departure) : RamseyProperty 47 185 :=
  ramsey_from_profiles (OddGeneralActualLayerStop.from_initial first)
    (OddGeneralActualLayerStop.from_initial second) depart

#print axioms ramsey_from_profiles
#print axioms ramsey
end Erdos556External.Odd47TwoCuts
