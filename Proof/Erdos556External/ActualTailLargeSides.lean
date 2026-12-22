module
import all Erdos556External.ActualSparseSideBounds

/-! Private #556, Christian Hissibini. SAME recruited sparse stage and
actual nucleus/J alternative, now with both side bounds>23m/10 derived
from the real edge budget, complete exterior and actual side ceilings.
Candidate until independent fresh/native replay. No return claim.
-/
namespace Erdos556External.ActualTailLargeSides
open Erdos556 BipartiteLayerTransport ActualBipartiteLayers SaturatedExterior
open ExteriorPartitionBudget DominantBudgetRecruitment ActualTailJFromSparse
set_option autoImplicit false

theorem recruit_same_stage_with_large_sides {m : Nat} (tail : 1499≤m)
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
      ((∃ side : Bool,NucleusIn colour red green (stage initial colour blue j side) m) ∨
       ∃ frame : CleanCut colour red green blue (stage initial colour blue j)
         (exterior (stage initial colour blue j)) (CoreBudgetTail.cutoff m),
         (∀ i,72*m<25*(frame.clean i).length+50) ∧
         (∀ i,(frame.clean i).length≤3*m+1) ∧
         CoreBudgetTail.cutoff m+2≤frame.order) := by
  obtain ⟨j,budget,large,cap,distinct,fullPaths,shortPaths,sparse,branch⟩ :=
    ActualTailJFromSparse.recruit_same_sparse_stage_J_or_nucleus tail initial colour symmetric red green blue
      rg rb gb initialPaths initialDistinct initialApart initialIndependent cycleFree initialLower stableCap dominant
  have both := ActualSparseSideBounds.at_actual_sparse_stage tail initial colour symmetric blue
    initialPaths initialDistinct initialApart initialIndependent cycleFree stableCap dominant budget large sparse
  exact ⟨j,budget,large,cap,distinct,fullPaths,shortPaths,sparse,both,branch⟩

#check recruit_same_stage_with_large_sides
#print axioms recruit_same_stage_with_large_sides
end Erdos556External.ActualTailLargeSides
