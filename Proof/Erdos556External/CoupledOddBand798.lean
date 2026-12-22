module
import all Erdos556External.ActualIteratedWindows798
import all Erdos556External.CoupledSeededJReturn798
import all Erdos556External.CoupledAbsentSeedReturn798

/-! Private selected coupled-band candidate. Christian Hissibini.
r85 BLOC2-SEUIL-798 and Appendix A. This target supplies every graph
premise from the colouring, then exhausts both-seed and absent-seed cases.
No scientific admission is claimed before replay and native closure.
-/
namespace Erdos556External.CoupledOddBand798
open Erdos556 BipartiteLayerTransport ActualBipartiteLayers DominantBudgetRecruitment
open ActualFullClasses
set_option autoImplicit false

theorem ramsey_m {m : Nat} (lowerM : 798≤m) (upperM : m≤1322) :
    RamseyProperty (2*m+1) (8*m+1) := by
  classical
  intro colour symmetric
  by_contra cycleFree
  obtain ⟨blue,red,green,rg,rb,gb,density,initial,initialPaths,initialDistinct,initialApart,
    initialIndependent,initialLower,j,budget,cutLarge,threshold,cutCap,cutDistinct,fullPaths,
    shortPaths,sparse,both,frame,cleanLower,cleanUpper,jLower,F,first,⟨windows⟩⟩ :=
    ActualIteratedWindows798.recruit lowerM upperM colour symmetric cycleFree
  obtain ⟨_,sideLower,_,manyJ⟩ := ActualCleanedProfile798.bounds lowerM upperM frame cutLarge threshold cleanUpper
  have cliqueBounds := ActualCleanedProfile798.clique_bounds lowerM upperM colour symmetric
    red green blue rg _ _ frame sideLower manyJ cycleFree
  by_cases redSeed : ∃ side,AbsentSeedStructure.Seed colour first.other
      (lowContacts colour F.chosen F.W 3 (frame.clean side)) (frame.clean side)
  · by_cases greenSeed : ∃ side,AbsentSeedStructure.Seed colour F.chosen
        (lowContacts colour first.other F.W 2 (frame.clean side)) (frame.clean side)
    · exact cycleFree (CoupledSeededJReturn798.close_if_both_seeds lowerM upperM colour symmetric
        red green blue rg _ _ frame F first windows redSeed greenSeed)
    · exact cycleFree (CoupledAbsentSeedReturn798.red_cycle_from_no_green_seed lowerM upperM colour symmetric
        red green blue rg _ _ frame F first windows sideLower cliqueBounds cycleFree
        (fun seed => greenSeed ⟨false,seed⟩))
  · exact cycleFree (CoupledAbsentSeedReturn798.green_cycle_from_no_red_seed lowerM upperM colour symmetric
      red green blue rg _ _ frame F first windows sideLower cliqueBounds cycleFree
      (fun seed => redSeed ⟨false,seed⟩))

/-- Exact Appendix A statement, restricted only by the coupled-band indices. -/
theorem annexA_coupled (n : Nat) (lower : 1597≤n) (upper : n≤2645) (odd : n%2=1) :
    AnnexA n (4*n-3) := by
  let m := n/2
  have same : n=2*m+1 := by dsimp only [m];omega
  have lowerM : 798≤m := by dsimp only [m];omega
  have upperM : m≤1322 := by dsimp only [m];omega
  have order : 4*n-3=8*m+1 := by omega
  have conclusion : AnnexA (2*m+1) (8*m+1) :=
    (annexA_iff_ramseyProperty (by omega : 2≤2*m+1)).mpr (ramsey_m lowerM upperM)
  simpa only [←same,←order] using conclusion

#check ramsey_m
#print axioms ramsey_m
#check annexA_coupled
#print axioms annexA_coupled
end Erdos556External.CoupledOddBand798
