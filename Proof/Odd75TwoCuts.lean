module
public meta import Lean.PrivateName
import all OddGeneralActualLayerStop
import all OddFlexibleSaturatedBudget
import all OddFlexibleShoreCaps
import all OddFlexibleTwoCuts
import all Odd75DominantCeiling
import all OddFlexibleOverlap
import all Erdos556External.OddTwoCuts188

/-! Private, Christian Hissibini. The two-cut graph argument
from the sole remaining departure assumption, with the density-strengthened
two-cut overlap. -/
namespace Erdos556External.Odd75TwoCuts

open Erdos556 RamseyC9 OddCutBudgetArithmetic188 OddTwoCuts188
open OddFixedActualLayerStop188 ActualBipartiteLayers BipartiteLayerTransport
open OddGeneralLayerSchedule
set_option autoImplicit false
set_option maxRecDepth 16384

macro "c75CheckedPalette%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddTwoCuts188 name.getId))

macro "c75ExistingCut%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `OddFlexibleTwoCuts name.getId))

def Departure : Prop :=
  ∀ (colour : Erdos556.EdgeColouring 297) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle 75 colour →
    14406≤edges (m:=37) colour sym c →
    Odd62ActualLayerStop.InitialData (m:=37) colour c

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

theorem ramsey_from_profiles (firstStop : OddFlexibleTwoCuts.StopFromDeparture 37 14652)
    (secondStop : OddFlexibleTwoCuts.StopFromDeparture 37 14406)
    (depart : Departure) : RamseyProperty 75 297 := by
  classical
  let m := 37
  have fixed : m=37 := rfl
  have lower : 37≤m := by decide
  intro colour sym
  by_contra absence
  obtain ⟨blue,dominant⟩ := DominantColourDensity.recruit_dominant_colour m colour sym
  have density : 14652≤edges (m:=37) colour sym blue := by
    change 14652≤(colourGraph colour sym blue).edgeCount
    have value : (32*m*m+4*m+2)/3=14652 := by rw [fixed]
    rw [value] at dominant
    exact dominant
  have dominantEnough : 14406≤14652 := by decide
  obtain ⟨S⟩ := firstStop colour sym blue absence density
    (depart colour sym blue absence (dominantEnough.trans density))
  obtain ⟨first,same,extent,side,outer⟩ := (c75ExistingCut% Erdos556External.OddFlexibleTwoCuts.actual_cut) lower colour sym blue absence S
  have firstEdges : edges (m:=37) colour sym blue≤cap m ((exterior S.sides).length-2*m) := by
    rw [←same]
    exact (Nat.le_add_left _ _).trans first.budget
  have better : edges (m:=37) colour sym blue≤11*m^2+2*m+12 :=
    Odd75DominantCeiling.first_ceiling fixed colour sym blue absence
    S side outer firstEdges
  obtain ⟨red,green,rg,rb,gb⟩ := UniformOddTail.palette blue
  have partition : edges (m:=37) colour sym blue+edges (m:=37) colour sym red+
      edges (m:=37) colour sym green=total 37 :=
    palette_sum (m:=37) colour sym blue red green rb.symm gb.symm rg
  have finish (c d : Fin 3) (different : blue≠c)
      (ordered : edges (m:=37) colour sym d≤edges (m:=37) colour sym c)
      (all : edges (m:=37) colour sym blue+edges (m:=37) colour sym c+edges (m:=37) colour sym d=total 37) : False := by
    have ceilingValue : 11*m^2+2*m+12=15145 := by rw [fixed] <;> decide
    rw [ceilingValue] at better
    have totalValue : total 37=43956 := by decide
    rw [totalValue] at all
    have secondary : 14406≤edges (m:=37) colour sym c := by omega
    obtain ⟨T⟩ := secondStop colour sym c absence secondary (depart colour sym c absence secondary)
    obtain ⟨last,_,lastExtent,_,_⟩ := (c75ExistingCut% Erdos556External.OddFlexibleTwoCuts.actual_cut) lower colour sym c absence T
    refine (c75ExistingCut% Erdos556External.OddFlexibleTwoCuts.finish_overlap) lower different first last (by omega) ?_
    change sumFloor 37≤edges (m:=37) colour sym blue+edges (m:=37) colour sym c
    have jointValue : sumFloor 37=29304 := by decide
    rw [jointValue]
    omega
  by_cases ordered : edges (m:=37) colour sym green≤edges (m:=37) colour sym red
  · exact finish red green rb.symm ordered partition
  exact finish green red gb.symm (by omega) (by omega)

def first : Profile :=
  ⟨37,14652,213,[172, 194, 209, 213],by decide +kernel,by decide,by decide,by decide +kernel⟩

def second : Profile :=
  ⟨37,14406,213,[170, 191, 205, 212, 213],by decide +kernel,by decide,by decide,by decide +kernel⟩

theorem ramsey (depart : Departure) : RamseyProperty 75 297 :=
  ramsey_from_profiles (OddGeneralActualLayerStop.from_initial first)
    (OddGeneralActualLayerStop.from_initial second) depart

#print axioms ramsey_from_profiles
#print axioms ramsey
end Erdos556External.Odd75TwoCuts
