module
import all Erdos556External.ActualTailTypedNucleus
import all Erdos556External.NucleusTwoLargeClasses

/-! Private #556, Christian Hissibini. r85 BLOC1:
reduce the SAME actual nucleus alternative to one actual type of at most
2 witnesses and the other of at leastm+2, by constructing and excluding
the actual odd cycle when both types are large. No type/anchor premise
supplied. The remaining small-type/Hall return and full J return are OPEN.
-/
namespace Erdos556External.ActualTailOneSmallType
open Erdos556 BipartiteLayerTransport ActualBipartiteLayers SaturatedExterior
open ExteriorPartitionBudget DominantBudgetRecruitment ActualTailJFromSparse
set_option autoImplicit false

theorem recruit_same_stage_with_one_small_type {m : Nat} (tail : 1499≤m)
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
      ((∃ side : Bool,∃ F : ActualNucleusWitnessFrame.Data colour red green blue
          (stage initial colour blue j) side m,
          (∃ bit,(F.classList bit).length≤2 ∧ m+2≤(F.classList (!bit)).length) ∧
          (∀ bit,2≤(F.classList (!bit)).length → (F.richList bit).length≤m-2) ∧
          (∀ a∈stage initial colour blue j (!side),∀ x∈F.classList false,∀ y∈F.classList true,
            colour a x=F.cutColour → colour a y=F.cutColour → False) ∧
          (∀ bit,∀ a∈stage initial colour blue j (!side),∀ b∈stage initial colour blue j (!side),
            a≠b → F.Rich bit a → F.Rich bit b → colour a b=F.cliqueColour)) ∨
       ∃ frame : CleanCut colour red green blue (stage initial colour blue j)
         (exterior (stage initial colour blue j)) (CoreBudgetTail.cutoff m),
         (∀ i,72*m<25*(frame.clean i).length+50) ∧
         (∀ i,(frame.clean i).length≤3*m+1) ∧
         CoreBudgetTail.cutoff m+2≤frame.order) := by
  obtain ⟨j,budget,large,cap,distinct,fullPaths,shortPaths,sparse,both,branch⟩ :=
    ActualTailTypedNucleus.recruit_same_stage_with_typed_nucleus tail initial colour symmetric red green blue
      rg rb gb initialPaths initialDistinct initialApart initialIndependent cycleFree initialLower stableCap dominant
  refine ⟨j,budget,large,cap,distinct,fullPaths,shortPaths,sparse,both,?_⟩
  rcases branch with nucleus | cleanedJ
  · obtain ⟨side,F,richBound,oneType,richClique⟩ := nucleus
    have small : ∃ bit,(F.classList bit).length≤2 := by
      apply Classical.byContradiction
      intro noSmall
      have stocks : ∀ bit,3≤(F.classList bit).length := by
        intro bit
        have missing : ¬(F.classList bit).length≤2 := fun size => noSmall ⟨bit,size⟩
        omega
      exact NucleusTwoLargeClasses.impossible_when_both_types_large tail F symmetric cycleFree (both (!side)) stocks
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
    exact Or.inl ⟨side,F,⟨bit,small,largeType⟩,richBound,oneType,richClique⟩
  · exact Or.inr cleanedJ

#check recruit_same_stage_with_one_small_type
#print axioms recruit_same_stage_with_one_small_type
end Erdos556External.ActualTailOneSmallType
