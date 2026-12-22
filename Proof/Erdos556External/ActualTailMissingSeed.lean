module
import all Erdos556External.ActualSeededJReturn

/-! Private #556, Christian Hissibini. Actual-stage consequence of the
source both-seed forest closure. Under target-cycle absence, the SAME
recruited J must have a colour with no normalized seed in either side.
The absent-seed path and final J contradiction remain open. -/
namespace Erdos556External.ActualTailMissingSeed
open Erdos556 Erdos556External BipartiteLayerTransport DominantBudgetRecruitment
open ReserveWindow798 ActualTailReturnFactory ActualTailFirstWindow ActualTailFourWindows
open ActualBipartiteLayers SaturatedExterior ExteriorPartitionBudget ActualTailJFromSparse
open ActualFullClasses
set_option autoImplicit false

def MissingSeed {N m : Nat} {colour : EdgeColouring N} {red green blue : Fin 3}
    {sides : Bool → List (Fin N)} {exterior : List (Fin N)}
    {frame : CleanCut colour red green blue sides exterior (CoreBudgetTail.cutoff m)}
    {F : Factory frame} (first : FirstWindowData F) : Prop :=
    (∀ side,¬AbsentSeedStructure.Seed colour first.other
      (lowContacts colour F.chosen F.W 3 (frame.clean side)) (frame.clean side)) ∨
    (∀ side,¬AbsentSeedStructure.Seed colour F.chosen
      (lowContacts colour first.other F.W 2 (frame.clean side)) (frame.clean side))

theorem from_cycle_free {N m : Nat} (tail : 1499≤m)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (different : red≠green)
    (sides : Bool → List (Fin N)) (exterior : List (Fin N))
    (frame : CleanCut colour red green blue sides exterior (CoreBudgetTail.cutoff m))
    (F : Factory frame) (first : FirstWindowData F) (four : FourWindowData first)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) : MissingSeed first := by
  classical
  by_cases r : ∃ side,AbsentSeedStructure.Seed colour first.other
      (lowContacts colour F.chosen F.W 3 (frame.clean side)) (frame.clean side)
  · apply Or.inr
    intro side seed
    exact cycleFree (ActualSeededJReturn.close_if_both_seeds tail colour symmetric red green blue different
      sides exterior frame F first four r ⟨side,seed⟩)
  · exact Or.inl (fun side seed => r ⟨side,seed⟩)

theorem same_stage_missing_seed {m : Nat} (tail : 1499≤m)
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
    ∃ j,j≤TailLayerLengths.sourceSteps m ∧
      147*m<25*(pool (stage initial colour blue j)).length ∧
      (pool (stage initial colour blue j)).length<7*m-4 ∧
      (pool (stage initial colour blue j)).Nodup ∧
      ExactPaths (fun x y => colour x y=blue) (stage initial colour blue j) (6+2*j) (2*m-1) ∧
      ExactPaths (fun x y => colour x y=blue) (stage initial colour blue j) (2*m-4) (2*m-3) ∧
      ((pool (stage initial colour blue (j+1))).length-(pool (stage initial colour blue j)).length≤1) ∧
      (∀ side : Bool,23*m<10*(stage initial colour blue j side).length) ∧
      ∃ frame : CleanCut colour red green blue (stage initial colour blue j)
         (exterior (stage initial colour blue j)) (CoreBudgetTail.cutoff m),
         (∀ i,72*m<25*(frame.clean i).length+50) ∧
         (∀ i,(frame.clean i).length≤3*m+1) ∧
         CoreBudgetTail.cutoff m+2≤frame.order ∧
         ∃ F : Factory frame,∃ first : FirstWindowData F,∃ four : FourWindowData first,MissingSeed first := by
  obtain ⟨j,budget,large,cap,distinct,fullPaths,shortPaths,sparse,both,frame,sizes,upper,many,F,first,⟨four⟩⟩ :=
    ActualTailFourWindows.recruit_same_stage_four_windows tail initial colour symmetric red green blue
      rg rb gb initialPaths initialDistinct initialApart initialIndependent cycleFree initialLower stableCap dominant
  exact ⟨j,budget,large,cap,distinct,fullPaths,shortPaths,sparse,both,frame,sizes,upper,many,F,first,four,
    from_cycle_free tail colour symmetric red green blue rg _ _ frame F first four cycleFree⟩

#print axioms Erdos556External.ActualTailMissingSeed.same_stage_missing_seed

end Erdos556External.ActualTailMissingSeed
