module
import all Erdos556External.NoLargeClique798
import all Erdos556External.ActualTailJWithoutNucleus

/-! Private #556, Christian Hissibini.
Development for the next full J-return lot. Source r85:
IMPAIRS-SEPARATIONS-ET-CHEMINS.md, lines 103--123, and
IMPAIRS-HALL-FERMETURE-UNIFORME.md, initial cleaned-side/J bounds.
The actual reservoirs and actual target cycles are constructed by the
existing general connector. Only integer profiles are changed here.
No admission, no FLPS proof and no unconditional master claim.
-/
namespace Erdos556External.TailJGeometry
open Erdos556 CommonNeighbourPools DistinctRepresentatives
open SourceParityAttachments798
set_option autoImplicit false

def sideLower (m : Nat) := 72*m/25-1
def jLower (m : Nat) := 7*m/6+2
def maxMissing (m : Nat) := 2*m+1-cliqueCeiling m
def dOrder (m : Nat) := min m (sideLower m-2*m)
def wOrder (m : Nat) := min m (jLower m+1-maxMissing m)
def gapOrder (m : Nat) := 2*m+1-dOrder m-wOrder m

def Valid (m : Nat) : Prop :=
  2 ≤ m ∧ 0 < maxMissing m ∧ 0 < gapOrder m ∧
  gapOrder m+1 ≤ dOrder m ∧ 2*gapOrder m+1 ≤ wOrder m ∧
  wOrder m ≤ m ∧ dOrder m ≤ m ∧
  dOrder m+wOrder m+gapOrder m=2*m+1 ∧
  2*m+gapOrder m ≤ sideLower m ∧ m+1 ≤ dOrder m+wOrder m ∧
  dOrder m+2*m ≤ sideLower m ∧ wOrder m+maxMissing m ≤ jLower m+1

theorem valid_profile {m : Nat} (tail : 1499 ≤ m) : Valid m := by
  unfold Valid gapOrder dOrder wOrder sideLower jLower maxMissing cliqueCeiling
  omega

set_option maxRecDepth 4096 in
theorem exclude_large_clique {N m : Nat} (tail : 1499 ≤ m)
    (S T J : List (Fin N)) (ndS : S.Nodup) (ndT : T.Nodup) (ndJ : J.Nodup)
    (apart : ∀ s ∈ S,∀ t ∈ T,s ≠ t)
    (outsideJ : ∀ w ∈ J,∀ x ∈ S++T,w ≠ x)
    (sizeS : sideLower m ≤ S.length) (sizeT : sideLower m ≤ T.length)
    (sizeJ : jLower m ≤ J.length)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green : Fin 3) (different : red ≠ green)
    (paletteS : ∀ x ∈ S,∀ y ∈ S,x ≠ y → colour x y=red ∨ colour x y=green)
    (paletteT : ∀ x ∈ T,∀ y ∈ T,x ≠ y → colour x y=red ∨ colour x y=green)
    (paletteSJ : ∀ x ∈ S,∀ w ∈ J,colour x w=red ∨ colour x w=green)
    (paletteTJ : ∀ x ∈ T,∀ w ∈ J,colour x w=red ∨ colour x w=green)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour)
    (R : List (Fin N)) (ndR : R.Nodup) (subR : R ⊆ S)
    (cliqueR : ∀ x ∈ R,∀ y ∈ R,x ≠ y → colour x y=red)
    (large : cliqueCeiling m ≤ R.length) : False := by
  obtain ⟨two,_,gapPositive,dRoom,wRoom,wUpper,_,total,tSize,many,dBudget,wBudget⟩ := valid_profile tail
  have qSmall : R.length ≤ 2*m := by
    have lt := CliqueInsertion.clique_length_lt (by omega) R ndR colour red cliqueR cycleFree
    omega
  let t := 2*m+1-R.length
  obtain ⟨tPositive,tBound,twice,room⟩ := LargeCliqueProfile798.parameters large qSmall
  have positive : 0 < t := tPositive
  have target : R.length+t=2*m+1 := by dsimp [t];omega
  have noInsertion : ¬ MonochromaticCycle (R.length+t) colour := by rwa [target]
  let freeS := available S R
  have freeND : freeS.Nodup := ndS.filter _
  have freeInfo : ∀ x ∈ freeS,x ∈ S ∧ x ∉ R := fun x hx => (mem_available x S R).mp hx
  have freeOutside : ∀ x ∈ freeS,∀ r ∈ R,x ≠ r := by
    intro x hx r hr same
    exact (freeInfo x hx).2 (same ▸ hr)
  obtain ⟨lowD,lowDistinctD,lowSubsetD,lowLossD,_,lowDegreeD,_⟩ := CliqueInsertionCaps.actual_low_family
    positive R freeS ndR freeND twice freeOutside colour symmetric red green different
    (fun x hx r hr => paletteS x (freeInfo x hx).1 r (subR hr) (freeOutside x hx r hr)) cliqueR noInsertion
  have jOutside : ∀ w ∈ J,∀ r ∈ R,w ≠ r :=
    fun w hw r hr => outsideJ w hw r (List.mem_append_left _ (subR hr))
  have jPalette : ∀ w ∈ J,∀ r ∈ R,colour w r=red ∨ colour w r=green := by
    intro w hw r hr
    rw [symmetric w r]
    exact paletteSJ r (subR hr) w hw
  obtain ⟨lowW,lowDistinctW,lowSubsetW,lowLossW,_,lowDegreeW,_⟩ := CliqueInsertionCaps.actual_low_family
    positive R J ndR ndJ twice jOutside colour symmetric red green different jPalette cliqueR noInsertion
  have freeBudget := available_budget S R ndS
  change S.length ≤ freeS.length+R.length at freeBudget
  have enoughD : dOrder m ≤ lowD.length := by omega
  have enoughW : wOrder m ≤ lowW.length := by
    change 2*m+1-R.length ≤ maxMissing m at tBound
    dsimp [t] at lowLossW
    omega
  let D := lowD.take (dOrder m)
  let W := lowW.take (wOrder m)
  have ndD : D.Nodup := lowDistinctD.take
  have ndW : W.Nodup := lowDistinctW.take
  have lengthD : D.length=dOrder m := by simp only [D,List.length_take,Nat.min_eq_left enoughD]
  have lengthW : W.length=wOrder m := by simp only [W,List.length_take,Nat.min_eq_left enoughW]
  have dIn : ∀ x ∈ D,x ∈ lowD := fun x hx => List.mem_of_mem_take hx
  have wIn : ∀ x ∈ W,x ∈ lowW := fun x hx => List.mem_of_mem_take hx
  have dInS : ∀ x ∈ D,x ∈ S := fun x hx => (freeInfo x (lowSubsetD (dIn x hx))).1
  have wInJ : ∀ x ∈ W,x ∈ J := fun x hx => lowSubsetW (wIn x hx)
  have dwApart : ∀ d ∈ D,∀ w ∈ W,d ≠ w :=
    fun d hd w hw => (outsideJ w (wInJ w hw) d (List.mem_append_left _ (dInS d hd))).symm
  have familyND : (D++W).Nodup := List.nodup_append.mpr ⟨ndD,ndW,dwApart⟩
  have familyOutside : ∀ w ∈ D++W,∀ r ∈ R,w ≠ r := by
    intro w hw
    rcases List.mem_append.mp hw with hd | hj
    · exact freeOutside w (lowSubsetD (dIn w hd))
    · exact jOutside w (wInJ w hj)
  have familyDegree : ∀ w ∈ D++W,R.length ≤ (neighbours R colour green w).length+(2*t-1) := by
    intro w hw
    rcases List.mem_append.mp hw with hd | hj
    · exact lowDegreeD w (dIn w hd)
    · exact lowDegreeW w (wIn w hj)
  have familyMany : m+1 ≤ (D++W).length := by simp only [List.length_append,lengthD,lengthW];exact many
  have force : ∀ u ∈ D++W,∀ v ∈ D++W,u ≠ v →
      (colour u v=red ∨ colour u v=green) → colour u v=red := by
    intro u hu v hv diff palette
    exact LargeCliqueOppositeEdges.force_red_pair_from_defects (by omega) R (D++W) ndR familyND
      familyMany familyOutside colour symmetric red green familyDegree room cycleFree u v hu hv diff palette
  have redD : ∀ x ∈ D,∀ y ∈ D,x ≠ y → colour x y=red := by
    intro x hx y hy diff
    exact force x (List.mem_append_left _ hx) y (List.mem_append_left _ hy) diff
      (paletteS x (dInS x hx) y (dInS y hy) diff)
  have redDW : ∀ x ∈ D,∀ w ∈ W,colour x w=red := by
    intro x hx w hw
    exact force x (List.mem_append_left _ hx) w (List.mem_append_right _ hw) (dwApart x hx w hw)
      (paletteSJ x (dInS x hx) w (wInJ w hw))
  have outside : ∀ x ∈ T,∀ y ∈ (D++W)++R,x ≠ y := by
    intro x hx y hy
    rcases List.mem_append.mp hy with hf | hr
    · rcases List.mem_append.mp hf with hd | hw
      · exact (apart y (dInS y hd) x hx).symm
      · exact (outsideJ y (wInJ y hw) x (List.mem_append_right _ hx)).symm
    · exact (apart y (subR hr) x hx).symm
  have codegrees : ∀ w ∈ D++W,∀ z ∈ D++W,w ≠ z → m-1 ≤ (common R colour green w z).length := by
    intro w hw z hz _
    have first := familyDegree w hw
    have second := familyDegree z hz
    have intersection := degree_intersection R colour green w z
    omega
  exact ReservoirCliqueObstruction.impossible two gapPositive R D W T ndR ndD ndW ndT dwApart familyOutside
    outside (by rwa [lengthD]) (by rwa [lengthW]) (by rwa [lengthW])
    (by rwa [lengthD,lengthW]) (by omega) colour symmetric red green different redD redDW
    (fun x hx w hw => paletteTJ x hx w (wInJ w hw)) paletteT codegrees cycleFree


open BipartiteLayerTransport DominantBudgetRecruitment

theorem clique_bound_from_actual_cleaned_J {N m : Nat} (tail : 1499 ≤ m)
    (sides : Bool → List (Fin N)) (exterior : List (Fin N))
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (different : red ≠ green)
    (frame : CleanCut colour red green blue sides exterior (CoreBudgetTail.cutoff m))
    (sizes : ∀ i,72*m < 25*(frame.clean i).length+50)
    (many : CoreBudgetTail.cutoff m+2 ≤ frame.order)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour) :
    ∀ i (xs : List (Fin N)) c,c=red ∨ c=green → xs.Nodup → xs ⊆ frame.clean i →
      (∀ x ∈ xs,∀ y ∈ xs,x ≠ y → colour x y=c) → xs.length < cliqueCeiling m := by
  have lowerSizes : ∀ i,sideLower m ≤ (frame.clean i).length := by
    intro i
    have size := sizes i
    unfold sideLower
    omega
  let J := List.ofFn frame.labels
  have ndJ : J.Nodup := List.nodup_ofFn.mpr frame.injective
  have sizeJ : jLower m ≤ J.length := by simpa only [J,List.length_ofFn,jLower,CoreBudgetTail.cutoff] using many
  have member : ∀ i,∀ x ∈ frame.clean i,x ∈ pool frame.clean := by
    intro i x hx
    cases i
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ hx
  have cutPalette : ∀ i,∀ x ∈ frame.clean i,∀ w ∈ J,colour x w=red ∨ colour x w=green := by
    intro i x hx w hw
    obtain ⟨j,same⟩ := List.mem_ofFn.mp hw
    rw [← same]
    exact frame.cutPalette i x hx j
  have bound : ∀ i (xs : List (Fin N)) c,c=red ∨ c=green → xs.Nodup → xs ⊆ frame.clean i →
      (∀ x ∈ xs,∀ y ∈ xs,x ≠ y → colour x y=c) → xs.length < cliqueCeiling m := by
    intro i xs c choice distinct subset clique
    apply Nat.lt_of_not_ge
    intro large
    have apart : ∀ s ∈ frame.clean i,∀ t ∈ frame.clean (!i),s ≠ t := by
      have disjoint := (List.nodup_append.mp frame.distinct).2.2
      cases i
      · exact disjoint
      · exact fun s hs t ht => (disjoint t ht s hs).symm
    have outside : ∀ w ∈ J,∀ x ∈ frame.clean i++frame.clean (!i),w ≠ x := by
      intro w hw x hx
      obtain ⟨j,same⟩ := List.mem_ofFn.mp hw
      rw [← same]
      rcases List.mem_append.mp hx with left | right
      · exact (frame.outside x (member i x left) j).symm
      · exact (frame.outside x (member (!i) x right) j).symm
    rcases choice with redChoice | greenChoice
    · subst c
      exact exclude_large_clique tail (frame.clean i) (frame.clean (!i)) J
        (frame.eachDistinct i) (frame.eachDistinct (!i)) ndJ apart outside (lowerSizes i) (lowerSizes (!i)) sizeJ
        colour symmetric red green different (frame.internalPalette i) (frame.internalPalette (!i))
        (cutPalette i) (cutPalette (!i)) cycleFree xs distinct subset clique large
    · subst c
      exact exclude_large_clique tail (frame.clean i) (frame.clean (!i)) J
        (frame.eachDistinct i) (frame.eachDistinct (!i)) ndJ apart outside (lowerSizes i) (lowerSizes (!i)) sizeJ
        colour symmetric green red different.symm
        (fun x hx y hy diff => (frame.internalPalette i x hx y hy diff).symm)
        (fun x hx y hy diff => (frame.internalPalette (!i) x hx y hy diff).symm)
        (fun x hx w hw => (cutPalette i x hx w hw).symm)
        (fun x hx w hw => (cutPalette (!i) x hx w hw).symm) cycleFree xs distinct subset clique large
  exact bound

#print axioms Erdos556External.TailJGeometry.valid_profile
#print axioms Erdos556External.TailJGeometry.exclude_large_clique
#print axioms Erdos556External.TailJGeometry.clique_bound_from_actual_cleaned_J

end Erdos556External.TailJGeometry
