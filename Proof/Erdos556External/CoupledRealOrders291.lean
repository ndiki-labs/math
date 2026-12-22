module
import all Erdos556External.ActualAdaptiveJ291
import all Erdos556External.LowerCoupledProfiles701

/-! Private R70 necessary transport to numerical indices, Christian Hissibini.
Source r85 coupled orders, with the stronger side lower bound already
proved by R68. Orient the TWO ENTIRE real cleaned lists; do not pass to
arbitrary sublists. Their full sum remains explicit for every codegree.
Selected consumer: CoupledOddBand291. No Ramsey conclusion here.
-/
namespace Erdos556External.CoupledRealOrders291
open Erdos556 BipartiteLayerTransport ActualBipartiteLayers SaturatedExterior
open ExteriorPartitionBudget CoupledAdaptiveFrame291 DominantBudgetRecruitment
set_option autoImplicit false

theorem actual_exterior_strict {m : Nat} {colour : EdgeColouring (8*m+1)}
    (F : ActualSaturatedStage291.StageData colour) :
    2*m+1 ≤ (outer F).length := by
  have partition := (exterior_partition (cut F) F.distinct).length_eq
  change (pool (cut F)++outer F).length=(List.finRange (8*m+1)).length at partition
  simp only [List.length_append,List.length_finRange,pool] at partition
  have first := F.sideCaps false
  have last := F.sideCaps true
  change (cut F false).length ≤ 3*m at first
  change (cut F true).length ≤ 3*m at last
  omega

theorem orient_entire_clean_sides {m cutoff : Nat} {colour : EdgeColouring (8*m+1)}
    (F : ActualSaturatedStage291.StageData colour)
    (J : CleanCut colour F.red F.green F.blue (cut F) (outer F) cutoff) :
    ∃ first : Bool,
      (J.clean first).length ≤ (J.clean (!first)).length ∧
      5*m-(outer F).length ≤ (J.clean first).length ∧
      (8*m-(outer F).length+1)/2 ≤ (J.clean (!first)).length ∧
      8*m-(outer F).length ≤ (pool J.clean).length ∧
      (∀ i,(J.clean i).length ≤ 3*m) := by
  have bounds := correlated_clean_bounds F J
  have total : 8*m-(outer F).length ≤
      (J.clean false).length+(J.clean true).length := by
    simpa only [pool,List.length_append] using bounds.1
  by_cases sorted : (J.clean false).length ≤ (J.clean true).length
  · exact ⟨false,sorted,bounds.2.1 false,by simp only [Bool.not_false]; omega,bounds.1,bounds.2.2⟩
  · exact ⟨true,by simpa only [Bool.not_true] using Nat.le_of_lt (Nat.lt_of_not_ge sorted),
      bounds.2.1 true,by simp only [Bool.not_true]; omega,bounds.1,bounds.2.2⟩

theorem clique_missing_exact (m : Nat) :
    LowerCoupledProfiles701.maxMissing m=m/5 := by
  unfold LowerCoupledProfiles701.maxMissing SourceParityAttachments798.cliqueCeiling
  omega

end Erdos556External.CoupledRealOrders291
#print axioms Erdos556External.CoupledRealOrders291.actual_exterior_strict
#print axioms Erdos556External.CoupledRealOrders291.orient_entire_clean_sides
#print axioms Erdos556External.CoupledRealOrders291.clique_missing_exact
