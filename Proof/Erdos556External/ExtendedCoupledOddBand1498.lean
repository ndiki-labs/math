module
import all Erdos556External.ExtendedSeededJReturn1498
import all Erdos556External.ExtendedAbsentSeedReturn1498

/-! Private selected R65 candidate. Christian Hissibini.
The new odd interval2647..2997 is proved directly from the colouring,
then combined with the already proved R64 band and R60 uniform tail.
No new existence wrapper, scientific premise or axiom is introduced.
-/
namespace Erdos556External.ExtendedCoupledOddBand1498
open Erdos556 BipartiteLayerTransport ActualBipartiteLayers DominantBudgetRecruitment
open ActualFullClasses
set_option autoImplicit false
set_option maxRecDepth 16384

theorem ramsey_m {m : Nat} (lowerM : 1323≤m) (upperM : m≤1498) :
    RamseyProperty (2*m+1) (8*m+1) := by
  classical
  intro colour symmetric
  by_contra cycleFree
  obtain ⟨blue,red,green,rg,rb,gb,density,initial,initialPaths,initialDistinct,initialApart,
    initialIndependent,initialLower,j,budget,cutLarge,threshold,cutCap,cutDistinct,fullPaths,
    shortPaths,sparse,both,frame,cleanLower,cleanUpper,jLower⟩ :=
    ActualJFrame798.recruit (by omega) colour symmetric cycleFree
  obtain ⟨_,sideLower,_,manyJ⟩ := ExtendedCleanedProfile1498.bounds lowerM upperM frame cutLarge threshold cleanUpper
  have cliqueBounds := ExtendedCleanedProfile1498.clique_bounds lowerM upperM colour symmetric
    red green blue rg _ _ frame sideLower manyJ cycleFree
  obtain ⟨F⟩ := ExtendedReturnFactory1498.make_from_actual_J lowerM upperM _ _ colour symmetric
    red green blue rg frame cutLarge threshold cleanUpper cycleFree
  obtain ⟨first⟩ := ExtendedFirstWindow1498.recruit lowerM upperM colour symmetric
    red green blue rg _ _ frame F cycleFree
  obtain ⟨windows⟩ := ExtendedWindowIterations1498.recruit lowerM upperM colour symmetric
    red green blue _ _ frame F first sideLower cycleFree
  by_cases redSeed : ∃ side,AbsentSeedStructure.Seed colour first.other
      (lowContacts colour F.chosen F.W 3 (frame.clean side)) (frame.clean side)
  · by_cases greenSeed : ∃ side,AbsentSeedStructure.Seed colour F.chosen
        (lowContacts colour first.other F.W 2 (frame.clean side)) (frame.clean side)
    · exact cycleFree (ExtendedSeededJReturn1498.close_if_both_seeds lowerM upperM colour symmetric
        red green blue rg _ _ frame F first windows redSeed greenSeed)
    · exact cycleFree (ExtendedAbsentSeedReturn1498.red_cycle_from_no_green_seed lowerM upperM colour symmetric
        red green blue rg _ _ frame F first windows sideLower cliqueBounds cycleFree
        (fun seed => greenSeed ⟨false,seed⟩))
  · exact cycleFree (ExtendedAbsentSeedReturn1498.green_cycle_from_no_red_seed lowerM upperM colour symmetric
      red green blue rg _ _ frame F first windows sideLower cliqueBounds cycleFree
      (fun seed => redSeed ⟨false,seed⟩))

theorem annexA_extension (n : Nat) (lower : 2647≤n) (upper : n≤2997) (odd : n%2=1) :
    AnnexA n (4*n-3) := by
  let m := n/2
  have same : n=2*m+1 := by dsimp only [m];omega
  have lowerM : 1323≤m := by dsimp only [m];omega
  have upperM : m≤1498 := by dsimp only [m];omega
  have order : 4*n-3=8*m+1 := by omega
  have conclusion : AnnexA (2*m+1) (8*m+1) :=
    (annexA_iff_ramseyProperty (by omega : 2≤2*m+1)).mpr (ramsey_m lowerM upperM)
  simpa only [←same,←order] using conclusion

/-- Exact source-level statement on every odd length from1597 onward. -/
theorem annexA_all_odd_from1597 (n : Nat) (lower : 1597≤n) (odd : n%2=1) :
    AnnexA n (4*n-3) := by
  by_cases early : n≤2645
  · exact CoupledOddBand798.annexA_coupled n lower early odd
  · by_cases late : 2999≤n
    · exact UniformOddTail.annexA_uniform n late odd
    · exact annexA_extension n (by omega) (by omega) odd

#check ramsey_m
#print axioms ramsey_m
#check annexA_extension
#print axioms annexA_extension
#check annexA_all_odd_from1597
#print axioms annexA_all_odd_from1597
end Erdos556External.ExtendedCoupledOddBand1498
