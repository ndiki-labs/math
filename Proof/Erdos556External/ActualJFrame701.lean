module
import all Erdos556External.VariableInitialRecruitment
import all Erdos556External.CoupledSparseStage701
import all Erdos556External.CoupledSideBounds701
import all Erdos556External.CoupledNucleusFrame701
import all Erdos556External.CoupledNucleusReturn701

/-! R66 PRESELECTED CANDIDATE, not kernel-admitted. Christian Hissibini.
The lower701 domain must be proved by the actual terms below; this file
changes no original798 source or historical receipt. Structural helpers
are not progress units. Selected consumer: ActualJFrame701.recruit. -/

/-! Private selected upstream root, Christian Hissibini.
r85 layer reduction / same-stage nucleus exclusion / actual clean J.
All graph and initial path data are recruited from the counterexample.
This is a structural reduction, not a Ramsey conclusion on this domain.
Candidate until exact type, independent fresh kernel and native admission.
-/
namespace Erdos556External.ActualJFrame701
open Erdos556 BipartiteLayerTransport ActualBipartiteLayers SaturatedExterior
open ExteriorPartitionBudget DominantBudgetRecruitment ActualTailJFromSparse
set_option autoImplicit false

theorem recruit {m : Nat} (largeM : 701≤m)
    (colour : EdgeColouring (8*m+1)) (symmetric : ∀ x y,colour x y=colour y x)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) :
    ∃ blue red green : Fin 3,red≠green ∧ red≠blue ∧ green≠blue ∧
      CoreBudgetTail.dominantFloor m≤(RamseyC9.colourGraph colour symmetric blue).edgeCount ∧
      ∃ initial : Bool → List (Fin (8*m+1)),
        ExactPaths (fun x y => colour x y=blue) initial 6 (2*m-1) ∧
        (∀ i,(initial i).Nodup) ∧
        (∀ i,∀ x∈initial i,∀ y∈initial (!i),x≠y) ∧
        (∀ i,∀ x∈initial i,∀ y∈initial i,x≠y → colour x y≠blue) ∧
        4*m+1≤(pool initial).length ∧
        ∃ j : Nat,j≤CoupledLayerLengths798.sourceSteps m ∧
          147*m<25*(pool (stage initial colour blue j)).length ∧
          32*(m*m)<9*(((pool (stage initial colour blue j)).length-4*m)*
            ((pool (stage initial colour blue j)).length-4*m)) ∧
          (pool (stage initial colour blue j)).length<7*m-4 ∧
          (pool (stage initial colour blue j)).Nodup ∧
          ExactPaths (fun x y => colour x y=blue) (stage initial colour blue j) (6+2*j) (2*m-1) ∧
          ExactPaths (fun x y => colour x y=blue) (stage initial colour blue j) (2*m-4) (2*m-3) ∧
          ((pool (stage initial colour blue (j+1))).length-
            (pool (stage initial colour blue j)).length≤1) ∧
          (∀ side : Bool,23*m<10*(stage initial colour blue j side).length) ∧
          ∃ frame : CleanCut colour red green blue (stage initial colour blue j)
            (exterior (stage initial colour blue j)) (CoreBudgetTail.cutoff m),
            (∀ i,72*m<25*(frame.clean i).length+50) ∧
            (∀ i,(frame.clean i).length≤3*m+1) ∧ CoreBudgetTail.cutoff m+2≤frame.order := by
  classical
  obtain ⟨blue,density,initial,initialPaths,initialDistinct,initialApart,initialIndependent,initialLower⟩ :=
    VariableInitialRecruitment.recruit (by omega) colour symmetric cycleFree
  obtain ⟨red,green,rg,rb,gb⟩ := UniformOddTail.palette blue
  have stableCap := ActualOddStableCap.stable_cap (by omega) (Nat.le_refl (8*m+1))
    colour symmetric blue red green rb.symm gb.symm rg cycleFree
  obtain ⟨j,budget,cutLarge,threshold,cutCap,cutDistinct,fullPaths,shortPaths,sparse,branch⟩ :=
    CoupledSparseStage701.recruit_same_sparse_stage_J_or_nucleus largeM initial colour symmetric red green blue
      rg rb gb initialPaths initialDistinct initialApart initialIndependent cycleFree initialLower stableCap density
  have both := CoupledSideBounds701.at_actual_sparse_stage largeM initial colour symmetric blue
    initialPaths initialDistinct initialApart initialIndependent cycleFree stableCap density budget cutLarge sparse
  have selectedFrame : ∃ frame : CleanCut colour red green blue (stage initial colour blue j)
      (exterior (stage initial colour blue j)) (CoreBudgetTail.cutoff m),
      (∀ i,72*m<25*(frame.clean i).length+50) ∧
      (∀ i,(frame.clean i).length≤3*m+1) ∧ CoreBudgetTail.cutoff m+2≤frame.order := by
    rcases branch with nucleus | cleanedJ
    · obtain ⟨side,nucleus⟩ := nucleus
      obtain ⟨F⟩ := CoupledNucleusFrame701.at_actual_nucleus largeM initial colour symmetric red green blue
        rg rb gb initialPaths initialDistinct initialApart initialIndependent cycleFree budget cutCap sparse side nucleus
      have small : ∃ bit,(F.classList bit).length≤2 := by
        apply Classical.byContradiction
        intro noSmall
        have stocks : ∀ bit,3≤(F.classList bit).length := by
          intro bit
          have missing : ¬(F.classList bit).length≤2 := fun size => noSmall ⟨bit,size⟩
          omega
        exact CoupledNucleusReturn701.impossible_when_both_types_large largeM F symmetric cycleFree (both (!side)) stocks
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
      obtain ⟨T⟩ := CoupledNucleusReturn701.prepare_small_frame F largeM symmetric cycleFree (both (!side)) (!bit) largeType
      exact False.elim (cycleFree (CoupledNucleusReturn701.cycle T largeM symmetric))
    · exact cleanedJ
  obtain ⟨frame,cleanLower,cleanUpper,jLower⟩ := selectedFrame
  exact ⟨blue,red,green,rg,rb,gb,density,initial,initialPaths,initialDistinct,initialApart,
    initialIndependent,initialLower,j,budget,cutLarge,threshold,cutCap,cutDistinct,fullPaths,
    shortPaths,sparse,both,frame,cleanLower,cleanUpper,jLower⟩


#check recruit
#print axioms recruit
end Erdos556External.ActualJFrame701
