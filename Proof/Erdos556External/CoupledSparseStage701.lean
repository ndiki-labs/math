module
import all Erdos556External.ActualLargeCutWithoutUpper
import all Erdos556External.CoupledLayerStopping701
import all Erdos556External.UniformOddTail
import all Erdos556External.CoupledSaturated701

/-! R66 PRESELECTED CANDIDATE, not kernel-admitted. Christian Hissibini.
The lower701 domain must be proved by the actual terms below; this file
changes no original798 source or historical receipt. Structural helpers
are not progress units. Selected consumer: ActualJFrame701.recruit. -/

/-! Private #556, Christian Hissibini. Real tail stopping: stage ceilings
are derived from the GLOBAL stable cap and actual layer invariants; the
large-order alternative is refuted using FULL retained paths and the
proved Ramsey bound. No side ceiling/Upper/stopping index is supplied.
Initial departure and GLOBAL stable cap remain explicit. Candidate.
-/
namespace Erdos556External.CoupledSparseStage701
open RamseyC9 Erdos556 BipartiteLayerTransport ActualBipartiteLayers
set_option autoImplicit false

theorem recruit_sparse_stage {m : Nat} (tail : 701≤m)
    (initial : Bool → List (Fin (8*m+1)))
    (colour : Erdos556.EdgeColouring (8*m+1)) (symmetric : ∀ x y,colour x y=colour y x) (blue : Fin 3)
    (initialPaths : ExactPaths (fun x y => colour x y=blue) initial 6 (2*m-1))
    (initialDistinct : ∀ i,(initial i).Nodup)
    (initialApart : ∀ i,∀ x∈initial i,∀ y∈initial (!i),x≠y)
    (initialIndependent : ∀ i,∀ x∈initial i,∀ y∈initial i,x≠y → colour x y≠blue)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour)
    (initialLower : 4*m+1≤(pool initial).length)
    (stableCap : ∀ xs : List (Fin (8*m+1)),xs.Nodup →
      (∀ x∈xs,∀ y∈xs,x≠y → colour x y≠blue) → xs.length≤4*m-4)
    (dominant : (32*m*m+4*m+2)/3≤(colourGraph colour symmetric blue).edgeCount) :
    ∃ j,j≤CoupledLayerLengths798.sourceSteps m ∧
      147*m<25*(pool (stage initial colour blue j)).length ∧
      32*(m*m)<9*(((pool (stage initial colour blue j)).length-4*m)*
        ((pool (stage initial colour blue j)).length-4*m)) ∧
      6+2*j≤2*m-4 ∧
      (pool (stage initial colour blue j)).Nodup ∧
      (∀ i,∀ x∈stage initial colour blue j i,∀ y∈stage initial colour blue j i,
        x≠y → colour x y≠blue) ∧
      ExactPaths (fun x y => colour x y=blue) (stage initial colour blue j) (6+2*j) (2*m-1) ∧
      ExactPaths (fun x y => colour x y=blue) (stage initial colour blue j) (2*m-4) (2*m-3) ∧
      ((pool (stage initial colour blue (j+1))).length-(pool (stage initial colour blue j)).length≤1) ∧
      (pool (stage initial colour blue j)).length<7*m-4 := by
  have room (j : Nat) (budget : j≤CoupledLayerLengths798.sourceSteps m) : 6+2*j≤2*m-4 := by
    unfold CoupledLayerLengths798.sourceSteps at budget
    omega
  have sideCeiling : ∀ j,j≤CoupledLayerLengths798.sourceSteps m →
      ∀ i,(stage initial colour blue j i).length≤4*m-4 := by
    intro j budget i
    have bound := room j budget
    obtain ⟨distinct,_,independent,_⟩ := clean_actual_layers (by omega) initial colour symmetric blue
      initialPaths initialDistinct initialApart initialIndependent (by omega) cycleFree j (by omega)
    exact stableCap _ (distinct i) (independent i)
  obtain ⟨j,budget,large,threshold,retained,distinct,apart,independent,shortPaths,branch⟩ :=
    CoupledLayerStopping701.actual_stop_or_large_with_J_paths tail initial colour symmetric blue initialPaths
      initialDistinct initialApart initialIndependent cycleFree initialLower sideCeiling dominant
  obtain ⟨_,_,_,fullPaths⟩ := clean_actual_layers (by omega) initial colour symmetric blue initialPaths
    initialDistinct initialApart initialIndependent (by omega) cycleFree j (by omega)
  have cutDistinct : (pool (stage initial colour blue j)).Nodup :=
    List.nodup_append.mpr ⟨distinct false,distinct true,apart false⟩
  have cap := ActualLargeCutExclusion.order_bound (by omega) (stage initial colour blue j)
    cutDistinct colour symmetric blue independent fullPaths (by omega) (Nat.le_refl _) cycleFree stableCap
  have sparse : (pool (stage initial colour blue (j+1))).length-
      (pool (stage initial colour blue j)).length≤1 := by
    rcases branch with sparse | tooLarge
    · exact sparse
    · omega
  exact ⟨j,budget,large,threshold,retained,cutDistinct,independent,fullPaths,shortPaths,sparse,cap⟩

#check recruit_sparse_stage
#print axioms recruit_sparse_stage
end Erdos556External.CoupledSparseStage701

namespace Erdos556External.CoupledSparseStage701
open Erdos556 BipartiteLayerTransport ActualBipartiteLayers SaturatedExterior
open ExteriorPartitionBudget DominantBudgetRecruitment ActualTailJFromSparse
set_option autoImplicit false
theorem recruit_same_sparse_stage_J_or_nucleus {m : Nat} (tail : 701≤m)
    (initial : Bool → List (Fin (8*m+1)))
    (colour : EdgeColouring (8*m+1)) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (rg : red≠green) (rb : red≠blue) (gb : green≠blue)
    (initialPaths : ExactPaths (fun x y => colour x y=blue) initial 6 (2*m-1))
    (initialDistinct : ∀ i,(initial i).Nodup)
    (initialApart : ∀ i,∀ x∈initial i,∀ y∈initial (!i),x≠y)
    (initialIndependent : ∀ i,∀ x∈initial i,∀ y∈initial i,x≠y → colour x y≠blue)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour)
    (initialLower : 4*m+1≤(pool initial).length)
    (stableCap : ∀ xs : List (Fin (8*m+1)),xs.Nodup →
      (∀ x∈xs,∀ y∈xs,x≠y → colour x y≠blue) → xs.length≤4*m-4)
    (dominant : CoreBudgetTail.dominantFloor m≤(RamseyC9.colourGraph colour symmetric blue).edgeCount) :
    ∃ j,j≤CoupledLayerLengths798.sourceSteps m ∧
      147*m<25*(pool (stage initial colour blue j)).length ∧
      32*(m*m)<9*(((pool (stage initial colour blue j)).length-4*m)*
        ((pool (stage initial colour blue j)).length-4*m)) ∧
      (pool (stage initial colour blue j)).length<7*m-4 ∧
      (pool (stage initial colour blue j)).Nodup ∧
      ExactPaths (fun x y => colour x y=blue) (stage initial colour blue j) (6+2*j) (2*m-1) ∧
      ExactPaths (fun x y => colour x y=blue) (stage initial colour blue j) (2*m-4) (2*m-3) ∧
      ((pool (stage initial colour blue (j+1))).length-(pool (stage initial colour blue j)).length≤1) ∧
      ((∃ side : Bool,NucleusIn colour red green (stage initial colour blue j side) m) ∨
       ∃ frame : CleanCut colour red green blue (stage initial colour blue j)
         (exterior (stage initial colour blue j)) (CoreBudgetTail.cutoff m),
         (∀ i,72*m<25*(frame.clean i).length+50) ∧
         (∀ i,(frame.clean i).length≤3*m+1) ∧
         CoreBudgetTail.cutoff m+2≤frame.order) := by
  obtain ⟨j,budget,cutLarge,threshold,room,cutDistinct,independent,fullPaths,shortPaths,sparse,cutCap⟩ :=
    CoupledSparseStage701.recruit_sparse_stage tail initial colour symmetric blue initialPaths
      initialDistinct initialApart initialIndependent cycleFree initialLower stableCap dominant
  refine ⟨j,budget,cutLarge,threshold,cutCap,cutDistinct,fullPaths,shortPaths,sparse,?_⟩
  let sides := stage initial colour blue j
  let ext := exterior sides
  change (pool (stage initial colour blue (j+1))).length-(pool sides).length≤1 at sparse
  have distinct : ∀ i,(sides i).Nodup := by
    have pair := List.nodup_append.mp cutDistinct
    intro i;cases i
    · exact pair.1
    · exact pair.2.1
  have apart : ∀ i,∀ x∈sides i,∀ y∈sides (!i),x≠y := by
    have pair := (List.nodup_append.mp cutDistinct).2.2
    intro i x xIn y yIn
    cases i
    · exact pair x xIn y yIn
    · exact Ne.symm (pair y yIn x xIn)
  by_cases oversized : ∃ i,3*m+1≤(sides i).length
  · obtain ⟨side,large⟩ := oversized
    left
    refine ⟨side,?_⟩
    have palette : ∀ x∈sides side,∀ y∈sides side,x≠y → colour x y=red ∨ colour x y=green := by
      intro x xIn y yIn different
      exact CleanedBluePalette.remaining_two_colours red green blue _ rg rb gb
        (independent side x xIn y yIn different)
    exact NucleusRecruitment.nucleus_from_actual_list_under_consecutive_upper (by omega)
      (AlternatingCycleWindow.upper_of_six (by omega)) (sides side) (distinct side) large
      colour symmetric red green palette cycleFree
  · right
    have strongSideSizes : ∀ i,(sides i).length≤3*m := by
      intro i
      have noLarge : ¬3*m+1≤(sides i).length := fun large => oversized ⟨i,large⟩
      omega
    have sideSizes : ∀ i,(sides i).length≤3*m+1 := by
      intro i;have := strongSideSizes i;omega
    have partition := exterior_partition sides cutDistinct
    have extDistinct : ext.Nodup := (List.nodup_finRange _).filter _
    have outside : ∀ x∈ext,x∉pool sides :=
      fun x hx => ((DistinctRepresentatives.mem_available x (List.finRange _) _).mp hx).2
    have total := partition.length_eq
    change (pool sides++ext).length=(List.finRange (8*m+1)).length at total
    simp only [List.length_append,List.length_finRange] at total
    have cutTotal : (pool sides).length=(sides false).length+(sides true).length := by
      simp only [pool,List.length_append]
    have unionDistinct := MultipleLayerBudget.multiple_union_distinct (by omega) sides ext extDistinct apart
      outside colour symmetric blue fullPaths (by omega) (Nat.le_refl _) cycleFree
    have qExact := (MultipleLayerBudget.union_perm_domain sides ext colour blue extDistinct unionDistinct).length_eq
    have growth := exact_growth initial colour blue j
    have few : (multipleDomain sides ext colour blue).length≤1 := by
      change (pool (stage initial colour blue (j+1))).length=
        (pool sides).length+(multiple sides ext colour blue false++multiple sides ext colour blue true).length at growth
      omega
    have lowExterior : 2*m≤ext.length := by
      have left := strongSideSizes false
      have right := strongSideSizes true
      omega
    have highExterior : 25*ext.length<53*m+25 := by
      change 147*m<25*(pool sides).length at cutLarge
      omega
    obtain ⟨frame⟩ := CoupledSaturated701.recruit_from_saturated_cut tail sides ext partition
      cutDistinct extDistinct apart outside colour symmetric red green blue rg rb gb independent fullPaths
      room (Nat.le_refl _) cycleFree sideSizes few lowExterior highExterior dominant
    obtain ⟨lower,upper,many⟩ := SaturatedRecruitmentTail.cleaned_source_bounds sides ext colour
      red green blue frame sideSizes cutLarge
    exact ⟨frame,lower,upper,many⟩


#check recruit_same_sparse_stage_J_or_nucleus
#print axioms recruit_same_sparse_stage_J_or_nucleus
end Erdos556External.CoupledSparseStage701
