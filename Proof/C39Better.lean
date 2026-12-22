module
import all C39Ceiling
import all C39SecondStop
import all C39ShoreOverlap
import all C39DominantCeiling

namespace Erdos556External.C39Better

open Erdos556 RamseyC9 OddCutBudgetArithmetic188 OddTwoCuts188
open OddFixedActualLayerStop188 ActualBipartiteLayers BipartiteLayerTransport
open OddCutGeometry188 OddCutDefect188 ExteriorPartitionBudget SaturatedExterior
set_option autoImplicit false

def Departure : Prop :=
  ∀ (colour : Erdos556.EdgeColouring 153) (symmetric : ∀ x y,colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle 39 colour → 3825≤edges (m:=19) colour symmetric c →
    Odd62ActualLayerStop.InitialData (m:=19) colour c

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

private def weaken {colour : Erdos556.EdgeColouring (8*19+1)} {c : Fin 3} (S : Stop (m:=19) colour c) :
    C39RelaxedStop.Stop (m:=19) colour c :=
  ⟨S.sides,S.lower,S.room,S.distinct,S.independent,S.paths,
    Nat.le_trans (Nat.le_succ _) S.enough,S.shoreLower,S.shoreUpper,S.few⟩

private theorem actual_cut (colour : Erdos556.EdgeColouring (8*19+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (absence : ¬MonochromaticCycle 39 colour) (S : Stop (m:=19) colour c) :
    ∃ cut : SaturatedCut (m:=19) colour sym c,
      cut.excess=(exterior S.sides).length-38 ∧ 1≤cut.excess ∧ cut.excess≤5 ∧
      cut.cut.left.card≤57 ∧ cut.cut.right.card≤57 ∧
      (cut.excess=1 → (cut.cut.missing colour c).card+edges (m:=19) colour sym c≤4016) ∧
      (∀ i,(S.sides i).length≤57) ∧ 39≤(exterior S.sides).length := by
  obtain ⟨smallShore,outside⟩ := C39ShoreCaps.strong_shore_caps (by decide) colour sym c absence (weaken S)
  change (∀ side,(S.sides side).length≤57) at smallShore
  change 39≤(exterior S.sides).length at outside
  have side : ∀ i,(S.sides i).length≤58 := fun i=>(smallShore i).trans (by decide)
  obtain ⟨cut,same,place⟩ := C39SaturatedBudget.from_actual_saturation (by decide)
    S.sides colour sym c absence S.distinct
    (by have enough := S.enough; change 110≤_ at enough; change 77≤_; omega)
    S.independent S.paths (by have room:=S.room;omega) (Nat.le_refl _) side (by omega) S.few
  change cut.excess=(exterior S.sides).length-38 at same
  have small := S.smallRest
  change 4*(exterior S.sides).length≤174 at small
  have shoreSize (i : Bool) : (S.sides i).toFinset.card≤57 := (List.toFinset_card_le _).trans (smallShore i)
  refine ⟨cut,same,by omega,by omega,?_,?_,?_,smallShore,outside⟩
  · rw [place]
    exact shoreSize false
  · rw [place]
    exact shoreSize true
  intro near
  have outsideSize : (exterior S.sides).length=39 := by omega
  rw [place]
  exact C39DominantCeiling.near_bound (m:=19) rfl colour sym c absence S side outsideSize

theorem ramsey_from_departure (departure : Departure) : RamseyProperty 39 153 := by
  classical
  intro colour sym
  by_contra absence
  obtain ⟨a,dominant⟩ := DominantColourDensity.recruit_dominant_colour 19 colour sym
  change 3876≤edges (m:=19) colour sym a at dominant
  obtain ⟨S⟩ := C39StopProfiles.first_stop colour sym a absence dominant
    (departure colour sym a absence (Nat.le_trans (by decide) dominant))
  obtain ⟨first,firstEq,firstLo,firstHi,aL,aR,firstNear,side,outside⟩ :=
    actual_cut colour sym a absence S
  have firstEdges : edges (m:=19) colour sym a≤cap 19 ((exterior S.sides).length-38) := by
    rw [←firstEq]
    exact (Nat.le_add_left _ _).trans first.budget
  have top : edges (m:=19) colour sym a≤3979 :=
    C39Selection.ceiling sym absence S side outside firstEdges
  obtain ⟨b,c,bc,ba,ca⟩ := UniformOddTail.palette a
  have partition := palette_sum (m:=19) colour sym a b c ba.symm ca.symm bc
  have finish (b c : Fin 3) (different : a≠b)
      (ordered : edges (m:=19) colour sym c≤edges (m:=19) colour sym b)
      (all : edges (m:=19) colour sym a+edges (m:=19) colour sym b+
        edges (m:=19) colour sym c=total 19) : False := by
    have medium : 3825≤edges (m:=19) colour sym b := by
      change edges (m:=19) colour sym a+edges (m:=19) colour sym b+edges (m:=19) colour sym c=11628 at all
      omega
    obtain ⟨T⟩ := C39SecondStop.stop colour sym b absence (Nat.le_trans (by decide) medium)
      (departure colour sym b absence medium)
    obtain ⟨second,_,secondLo,secondHi,bL,bR,secondNear,_,_⟩ := actual_cut colour sym b absence T
    have joint : sumFloor 19≤edges (m:=19) colour sym a+edges (m:=19) colour sym b := by
      change edges (m:=19) colour sym a+edges (m:=19) colour sym b+edges (m:=19) colour sym c=11628 at all
      change 7752≤edges (m:=19) colour sym a+edges (m:=19) colour sym b
      omega
    exact C39ShoreOverlap.impossible different first second firstLo firstHi secondLo secondHi
      aL aR bL bR firstNear secondNear joint
  by_cases ordered : edges (m:=19) colour sym c≤edges (m:=19) colour sym b
  · exact finish b c ba.symm ordered partition
  exact finish c b ca.symm (by omega) (by omega)

#print axioms ramsey_from_departure
end Erdos556External.C39Better
