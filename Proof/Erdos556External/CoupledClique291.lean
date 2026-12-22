module
import all Erdos556External.LowerLargeClique701

/-! Private R70 necessary actual clique recruitment, Christian Hissibini.
Source r85 coupled-order D/W reservoir construction. Parameterize only
numeric guards; every low family, endpoint and opposite return remains
constructed. Consumer: CoupledOddBand291, still OPEN. No Ramsey-domain
claim, no graph is reduced to a numerical view. Earlier proofs intact.
-/
namespace Erdos556External.CoupledClique291
open Erdos556 CommonNeighbourPools DistinctRepresentatives
open ReserveWindow798 SourceParityAttachments798
open LowerCoupledProfiles701 (maxMissing)
set_option autoImplicit false

def dOrder (m L : Nat) := min m (L-2*m)
def wOrder (m g : Nat) := min m (2*g-maxMissing m)
def gapOrder (m L g : Nat) := 2*m+1-dOrder m L-wOrder m g

def Valid (m L g : Nat) : Prop :=
  2≤m ∧ 0<maxMissing m ∧ 0<gapOrder m L g ∧
  gapOrder m L g+1≤dOrder m L ∧ 2*gapOrder m L g+1≤wOrder m g ∧
  wOrder m g≤m ∧ dOrder m L≤m ∧ dOrder m L+wOrder m g+gapOrder m L g=2*m+1 ∧
  2*m+gapOrder m L g≤L ∧ m+1≤dOrder m L+wOrder m g ∧
  dOrder m L+2*m≤L ∧ wOrder m g+maxMissing m≤2*g
instance (m L g : Nat) : Decidable (Valid m L g) := inferInstanceAs (Decidable (_ ∧ _))

set_option maxRecDepth 16384 in
theorem exclude_large_clique {N m : Nat} (L g : Nat) (profile : Valid m L g)
    (S T J : List (Fin N)) (ndS : S.Nodup) (ndT : T.Nodup) (ndJ : J.Nodup)
    (apart : ∀ s ∈ S,∀ t ∈ T,s ≠ t)
    (outsideJ : ∀ w ∈ J,∀ x ∈ S++T,w ≠ x)
    (sizeS : L ≤ S.length) (sizeT : L ≤ T.length)
    (sizeJ : 2*g-1 ≤ J.length)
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
  obtain ⟨two,_,gapPositive,dRoom,wRoom,wUpper,_,total,tSize,many,dBudget,wBudget⟩ := profile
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
  have enoughD : dOrder m L ≤ lowD.length := by omega
  have enoughW : wOrder m g ≤ lowW.length := by
    change 2*m+1-R.length ≤ maxMissing m at tBound
    dsimp [t] at lowLossW
    omega
  let D := lowD.take (dOrder m L)
  let W := lowW.take (wOrder m g)
  have ndD : D.Nodup := lowDistinctD.take
  have ndW : W.Nodup := lowDistinctW.take
  have lengthD : D.length=dOrder m L := by simp only [D,List.length_take,Nat.min_eq_left enoughD]
  have lengthW : W.length=wOrder m g := by simp only [W,List.length_take,Nat.min_eq_left enoughW]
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


#check exclude_large_clique
#print axioms exclude_large_clique
end Erdos556External.CoupledClique291
