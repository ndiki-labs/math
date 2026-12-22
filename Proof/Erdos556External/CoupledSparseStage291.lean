module
import all Erdos556External.ActualLargeCutWithoutUpper
import all Erdos556External.CoupledLayerStopping291
import all Erdos556External.UniformOddTail

/-! R67 PRESELECTED CANDIDATE, not kernel-admitted. Christian Hissibini.
The lower291 domain must be proved by the actual terms below; this file
changes no original798 source or historical receipt. Structural helpers
are not progress units. Selected consumer: ActualSaturatedStage291.recruit. -/

/-! Private #556, Christian Hissibini. Real tail stopping: stage ceilings
are derived from the GLOBAL stable cap and actual layer invariants; the
large-order alternative is refuted using FULL retained paths and the
proved Ramsey bound. No side ceiling/Upper/stopping index is supplied.
Initial departure and GLOBAL stable cap remain explicit. Candidate.
-/
namespace Erdos556External.CoupledSparseStage291
open RamseyC9 Erdos556 BipartiteLayerTransport ActualBipartiteLayers
set_option autoImplicit false

theorem recruit_sparse_stage {m : Nat} (tail : 291≤m)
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
    ∃ j,j≤CoupledLayerLengths291.sourceSteps m ∧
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
  have room (j : Nat) (budget : j≤CoupledLayerLengths291.sourceSteps m) : 6+2*j≤2*m-4 := by
    unfold CoupledLayerLengths291.sourceSteps at budget
    omega
  have sideCeiling : ∀ j,j≤CoupledLayerLengths291.sourceSteps m →
      ∀ i,(stage initial colour blue j i).length≤4*m-4 := by
    intro j budget i
    have bound := room j budget
    obtain ⟨distinct,_,independent,_⟩ := clean_actual_layers (by omega) initial colour symmetric blue
      initialPaths initialDistinct initialApart initialIndependent (by omega) cycleFree j (by omega)
    exact stableCap _ (distinct i) (independent i)
  obtain ⟨j,budget,large,threshold,retained,distinct,apart,independent,shortPaths,branch⟩ :=
    CoupledLayerStopping291.actual_stop_or_large_with_J_paths tail initial colour symmetric blue initialPaths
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
end Erdos556External.CoupledSparseStage291
