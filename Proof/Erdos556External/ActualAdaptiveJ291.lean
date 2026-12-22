module
import all Erdos556External.CoupledJProfiles291

/-! Private R68 candidate, Christian Hissibini. r85 coupled orders291..700.
Recruit the actual J from the actual stage and certified SAME exterior p.
No initial path, stable cap, density, numerical profile, graph or J is an
input. NoCycle remains explicit: this is upstream of the Ramsey branch.
Selected final consumer CoupledOddBand291 remains OPEN. -/
namespace Erdos556External.ActualAdaptiveJ291
open Erdos556 BipartiteLayerTransport ActualBipartiteLayers SaturatedExterior
open ExteriorPartitionBudget DominantBudgetRecruitment CoupledAdaptiveFrame291
set_option autoImplicit false

theorem actual_exterior_admissible {m : Nat} (lower : 291≤m) (upper : m≤700)
    {colour : EdgeColouring (8*m+1)} (F : ActualSaturatedStage291.StageData colour) :
    CoupledJProfiles291.Admissible m (outer F).length := by
  have partition := (exterior_partition (cut F) F.distinct).length_eq
  change (pool (cut F)++outer F).length=(List.finRange (8*m+1)).length at partition
  simp only [List.length_append,List.length_finRange] at partition
  have lo : 2*m≤(outer F).length := F.outsideLower
  have hi : 25*(outer F).length<53*m+25 := F.outsideUpper
  have threshold := F.threshold
  change 32*(m*m)<9*(((pool (cut F)).length-4*m)*((pool (cut F)).length-4*m)) at threshold
  have same : (pool (cut F)).length-4*m=4*m+1-(outer F).length := by omega
  rw [same] at threshold
  exact ⟨lo,by omega,by simpa only [Nat.mul_assoc] using threshold⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem recruit {m : Nat} (lower : 291≤m) (upper : m≤700)
    (colour : EdgeColouring (8*m+1)) (symmetric : ∀ x y,colour x y=colour y x)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) :
    ∃ F : ActualSaturatedStage291.StageData colour,
      ∃ J : CleanCut colour F.red F.green F.blue (cut F) (outer F)
        (2*CoupledJProfiles291.witnesses m (outer F).length-3),
        8*m-(outer F).length≤(pool J.clean).length ∧
        (∀ i,5*m-(outer F).length≤(J.clean i).length) ∧
        (∀ i,(J.clean i).length≤3*m) := by
  obtain ⟨F⟩ := ActualSaturatedStage291.recruit lower colour symmetric cycleFree
  have admissible := actual_exterior_admissible lower upper F
  let P := CoupledJProfiles291.profile lower upper admissible
  obtain ⟨J⟩ := from_actual_stage lower F cycleFree P
  refine ⟨F,J,?_⟩
  exact correlated_clean_bounds F J

#check actual_exterior_admissible
#print axioms actual_exterior_admissible
#check recruit
#print axioms recruit
end Erdos556External.ActualAdaptiveJ291
