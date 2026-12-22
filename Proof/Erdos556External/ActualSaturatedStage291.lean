module
import all Erdos556External.VariableInitialRecruitment
import all Erdos556External.CoupledSparseStage291
import all Erdos556External.CoupledSideBounds291
import all Erdos556External.CoupledNucleusFrame291
import all Erdos556External.CoupledNucleusReturn291

/-! Private selected R67 graph root, Christian Hissibini. CANDIDATE.
Recruit ONE actual saturated stage directly from the colouring. Its
initial lists, iteration index, both sides and exterior are correlated
by definition. No J, supplied graph data, path, density or stable cap.
This structural reduction does not prove the odd Ramsey branch291..700.
The subsequent adaptive J budget and coupled finite coverage stay open.
-/
namespace Erdos556External.ActualSaturatedStage291
open Erdos556 BipartiteLayerTransport ActualBipartiteLayers SaturatedExterior
open ExteriorPartitionBudget DominantBudgetRecruitment
open ActualTailJFromSparse
set_option autoImplicit false

structure StageData {m : Nat} (colour : EdgeColouring (8*m+1)) where
  symmetric : ∀ x y,colour x y=colour y x
  blue : Fin 3
  red : Fin 3
  green : Fin 3
  rg : red≠green
  rb : red≠blue
  gb : green≠blue
  dominant : CoreBudgetTail.dominantFloor m≤(RamseyC9.colourGraph colour symmetric blue).edgeCount
  initial : Bool → List (Fin (8*m+1))
  initialPaths : ExactPaths (fun x y => colour x y=blue) initial 6 (2*m-1)
  initialDistinct : ∀ i,(initial i).Nodup
  initialApart : ∀ i,∀ x∈initial i,∀ y∈initial (!i),x≠y
  initialIndependent : ∀ i,∀ x∈initial i,∀ y∈initial i,x≠y → colour x y≠blue
  initialLower : 4*m+1≤(pool initial).length
  index : Nat
  budget : index≤CoupledLayerLengths291.sourceSteps m
  large : 147*m<25*(pool (stage initial colour blue index)).length
  threshold : 32*(m*m)<9*(((pool (stage initial colour blue index)).length-4*m)*
    ((pool (stage initial colour blue index)).length-4*m))
  retained : 6+2*index≤2*m-4
  distinct : (pool (stage initial colour blue index)).Nodup
  independent : ∀ i,∀ x∈stage initial colour blue index i,∀ y∈stage initial colour blue index i,
    x≠y → colour x y≠blue
  fullPaths : ExactPaths (fun x y => colour x y=blue) (stage initial colour blue index) (6+2*index) (2*m-1)
  shortPaths : ExactPaths (fun x y => colour x y=blue) (stage initial colour blue index) (2*m-4) (2*m-3)
  sparse : (pool (stage initial colour blue (index+1))).length-
    (pool (stage initial colour blue index)).length≤1
  cap : (pool (stage initial colour blue index)).length<7*m-4
  bothSides : ∀ i,23*m<10*(stage initial colour blue index i).length
  sideCaps : ∀ i,(stage initial colour blue index i).length≤3*m
  fewMultiple : (multipleDomain (stage initial colour blue index)
    (exterior (stage initial colour blue index)) colour blue).length≤1
  outsideLower : 2*m≤(exterior (stage initial colour blue index)).length
  outsideUpper : 25*(exterior (stage initial colour blue index)).length<53*m+25

theorem recruit {m : Nat} (lower : 291≤m)
    (colour : EdgeColouring (8*m+1)) (symmetric : ∀ x y,colour x y=colour y x)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) :
    Nonempty (StageData (m:=m) colour) := by
  classical
  obtain ⟨blue,density,initial,initialPaths,initialDistinct,initialApart,initialIndependent,initialLower⟩ :=
    VariableInitialRecruitment.recruit lower colour symmetric cycleFree
  obtain ⟨red,green,rg,rb,gb⟩ := UniformOddTail.palette blue
  have stableCap := ActualOddStableCap.stable_cap (by omega) (Nat.le_refl (8*m+1))
    colour symmetric blue red green rb.symm gb.symm rg cycleFree
  obtain ⟨j,budget,large,threshold,room,cutDistinct,independent,fullPaths,shortPaths,sparse,cap⟩ :=
    CoupledSparseStage291.recruit_sparse_stage lower initial colour symmetric blue
      initialPaths initialDistinct initialApart initialIndependent cycleFree initialLower stableCap density
  have both := CoupledSideBounds291.at_actual_sparse_stage lower initial colour symmetric blue
    initialPaths initialDistinct initialApart initialIndependent cycleFree stableCap density budget large sparse
  let sides := stage initial colour blue j
  let ext := exterior sides
  have eachDistinct : ∀ i,(sides i).Nodup := by
    have split := List.nodup_append.mp cutDistinct
    intro i;cases i
    · exact split.1
    · exact split.2.1
  have apart : ∀ i,∀ x∈sides i,∀ y∈sides (!i),x≠y := by
    have split := (List.nodup_append.mp cutDistinct).2.2
    intro i x hx y hy
    cases i
    · exact split x hx y hy
    · exact (split y hy x hx).symm
  have noNucleus (side : Bool) (nucleus : NucleusIn colour red green (sides side) m) : False := by
    obtain ⟨F⟩ := CoupledNucleusFrame291.at_actual_nucleus lower initial colour symmetric red green blue
      rg rb gb initialPaths initialDistinct initialApart initialIndependent cycleFree budget cap sparse side nucleus
    have small : ∃ bit,(F.classList bit).length≤2 := by
      apply Classical.byContradiction
      intro absent
      have stocks : ∀ bit,3≤(F.classList bit).length := by
        intro bit
        have missing : ¬(F.classList bit).length≤2 := fun bound => absent ⟨bit,bound⟩
        omega
      exact CoupledNucleusReturn291.impossible_when_both_types_large lower F symmetric cycleFree (both (!side)) stocks
    obtain ⟨bit,small⟩ := small
    have partition : (F.classList bit).length+(F.classList (!bit)).length=F.witnesses.length := by
      have total := NucleusTypedReserve.classes_partition_lengths F.witnesses F.labels
      cases bit
      · exact total
      · change (F.classList true).length+(F.classList false).length=F.witnesses.length
        rw [Nat.add_comm]
        exact total
    have stock := F.stock
    have largeType : m+2≤(F.classList (!bit)).length := by omega
    obtain ⟨T⟩ := CoupledNucleusReturn291.prepare_small_frame F lower symmetric cycleFree (both (!side)) (!bit) largeType
    exact cycleFree (CoupledNucleusReturn291.cycle T lower symmetric)
  have sideCaps : ∀ side,(sides side).length≤3*m := by
    intro side
    apply Nat.le_of_not_lt
    intro big
    have palette : ∀ x∈sides side,∀ y∈sides side,x≠y → colour x y=red ∨ colour x y=green := by
      intro x hx y hy different
      exact CleanedBluePalette.remaining_two_colours red green blue _ rg rb gb
        (independent side x hx y hy different)
    exact noNucleus side (NucleusRecruitment.nucleus_from_actual_list_under_consecutive_upper
      (by omega) (AlternatingCycleWindow.upper_of_six (by omega)) (sides side) (eachDistinct side)
      (by omega) colour symmetric red green palette cycleFree)
  have partition := exterior_partition sides cutDistinct
  have extDistinct : ext.Nodup := (List.nodup_finRange _).filter _
  have outside : ∀ x∈ext,x∉pool sides :=
    fun x hx => ((DistinctRepresentatives.mem_available x (List.finRange _) _).mp hx).2
  have unionDistinct := MultipleLayerBudget.multiple_union_distinct (by omega) sides ext extDistinct apart
    outside colour symmetric blue fullPaths (by omega) (Nat.le_refl _) cycleFree
  have qExact := (MultipleLayerBudget.union_perm_domain sides ext colour blue extDistinct unionDistinct).length_eq
  have growth := exact_growth initial colour blue j
  change (pool (stage initial colour blue (j+1))).length-(pool sides).length≤1 at sparse
  have few : (multipleDomain sides ext colour blue).length≤1 := by
    change (pool (stage initial colour blue (j+1))).length=
      (pool sides).length+(multiple sides ext colour blue false++multiple sides ext colour blue true).length at growth
    omega
  have total := partition.length_eq
  change (pool sides++ext).length=(List.finRange (8*m+1)).length at total
  simp only [List.length_append,List.length_finRange] at total
  have cutTotal : (pool sides).length=(sides false).length+(sides true).length := by
    simp only [pool,List.length_append]
  have outsideLower : 2*m≤ext.length := by
    have first := sideCaps false
    have last := sideCaps true
    omega
  have outsideUpper : 25*ext.length<53*m+25 := by
    change 147*m<25*(pool sides).length at large
    omega
  exact ⟨{
    symmetric := symmetric
    blue := blue
    red := red
    green := green
    rg := rg
    rb := rb
    gb := gb
    dominant := density
    initial := initial
    initialPaths := initialPaths
    initialDistinct := initialDistinct
    initialApart := initialApart
    initialIndependent := initialIndependent
    initialLower := initialLower
    index := j
    budget := budget
    large := large
    threshold := threshold
    retained := room
    distinct := cutDistinct
    independent := independent
    fullPaths := fullPaths
    shortPaths := shortPaths
    sparse := sparse
    cap := cap
    bothSides := both
    sideCaps := sideCaps
    fewMultiple := few
    outsideLower := outsideLower
    outsideUpper := outsideUpper }⟩

#print StageData
#check recruit
#print axioms recruit
end Erdos556External.ActualSaturatedStage291
