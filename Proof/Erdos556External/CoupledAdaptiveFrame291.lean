module
import all Erdos556External.ActualSaturatedStage291
import all Erdos556External.BalancedCutProduct

/-! Private R68 candidate, Christian Hissibini. Source r85 coupled orders:
the exterior p selects g and the actual global deletion budget. The
profile is purely numeric; no J, path, palette or surplus is supplied.
Selected consumer: CoupledOddBand291 (still open). Structural supports
have zero progress units. Profile existence/finite coverage is OPEN.
-/
namespace Erdos556External.CoupledAdaptiveFrame291
open Erdos556 BipartiteLayerTransport ActualBipartiteLayers SaturatedExterior
open ExteriorPartitionBudget DominantBudgetRecruitment
set_option autoImplicit false

structure NumericProfile (m p : Nat) where
  witnesses : Nat
  slack : 2*witnesses-3+2≤p+(3*m+1)
  dense : p+2<2*((2*witnesses-3)+1)
  strict : (8*m+1-p)^2/4+2*p+(3*m+1)-2+
    RamseyC9.deletionBudget (2*witnesses-3) (p-1)<CoreBudgetTail.dominantFloor m

noncomputable def cut {m : Nat} {colour : EdgeColouring (8*m+1)}
    (F : ActualSaturatedStage291.StageData colour) := stage F.initial colour F.blue F.index

noncomputable def outer {m : Nat} {colour : EdgeColouring (8*m+1)}
    (F : ActualSaturatedStage291.StageData colour) := exterior (cut F)

theorem from_actual_stage {m : Nat} (lower : 291≤m)
    {colour : EdgeColouring (8*m+1)} (F : ActualSaturatedStage291.StageData colour)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour)
    (P : NumericProfile m (outer F).length) :
    Nonempty (CleanCut colour F.red F.green F.blue (cut F) (outer F) (2*P.witnesses-3)) := by
  classical
  have eachDistinct : ∀ i,(cut F i).Nodup := by
    have split := List.nodup_append.mp F.distinct
    intro i;cases i
    · exact split.1
    · exact split.2.1
  have apart : ∀ i,∀ x∈cut F i,∀ y∈cut F (!i),x≠y := by
    have split := (List.nodup_append.mp F.distinct).2.2
    intro i x hx y hy;cases i
    · exact split x hx y hy
    · exact (split y hy x hx).symm
  have partition := exterior_partition (cut F) F.distinct
  have outside : ∀ x∈outer F,x∉pool (cut F) :=
    fun x hx => ((DistinctRepresentatives.mem_available x (List.finRange _) _).mp hx).2
  have total := partition.length_eq
  change (pool (cut F)++outer F).length=(List.finRange (8*m+1)).length at total
  simp only [List.length_append,List.length_finRange,pool] at total
  have cutSize : (cut F false).length+(cut F true).length=8*m+1-(outer F).length := by omega
  have product := BalancedCutProduct.product_cap (cut F false).length (cut F true).length
  rw [cutSize] at product
  have global : (cut F false).length*(cut F true).length+2*(outer F).length+(3*m+1)-2+
      RamseyC9.deletionBudget (2*P.witnesses-3) ((outer F).length-1)<
      (RamseyC9.colourGraph colour F.symmetric F.blue).edgeCount := by
    have strict := P.strict
    rw [pow_two] at strict
    have dominant := F.dominant
    omega
  have sizes : ∀ i,(cut F i).length≤3*m+1 := by
    intro i;have bound : (cut F i).length≤3*m := F.sideCaps i;omega
  have exteriorLower : 2*m≤(outer F).length := F.outsideLower
  exact recruit_from_global_budget (by omega) (cut F) (outer F) partition F.distinct
    ((List.nodup_finRange _).filter _) apart outside colour F.symmetric F.red F.green F.blue
    F.rg F.rb F.gb F.independent F.fullPaths F.retained (Nat.le_refl _) cycleFree
    (3*m+1) (2*P.witnesses-3) sizes F.fewMultiple (by omega)
    P.slack global P.dense

theorem correlated_clean_bounds {m cutoff : Nat}
    {colour : EdgeColouring (8*m+1)} (F : ActualSaturatedStage291.StageData colour)
    (J : CleanCut colour F.red F.green F.blue (cut F) (outer F) cutoff) :
    8*m-(outer F).length≤(pool J.clean).length ∧
    (∀ i,5*m-(outer F).length≤(J.clean i).length) ∧
    (∀ i,(J.clean i).length≤3*m) := by
  have total := (exterior_partition (cut F) F.distinct).length_eq
  change (pool (cut F)++outer F).length=(List.finRange (8*m+1)).length at total
  simp only [List.length_append,List.length_finRange,pool] at total
  have totalLoss := J.totalLoss
  simp only [pool,List.length_append] at totalLoss
  have cleanLength : (pool J.clean).length=(J.clean false).length+(J.clean true).length := by
    simp only [pool,List.length_append]
  have caps : ∀ i,(cut F i).length≤3*m := F.sideCaps
  refine ⟨by omega,?_,?_⟩
  · intro i
    have loss := J.eachLoss i
    have first := caps false
    have last := caps true
    cases i <;> omega
  · intro i
    exact Nat.le_trans ((J.eachDistinct i).length_le_of_subset (J.subset i)) (F.sideCaps i)

#check from_actual_stage
#print axioms from_actual_stage
#check correlated_clean_bounds
#print axioms correlated_clean_bounds
end Erdos556External.CoupledAdaptiveFrame291
