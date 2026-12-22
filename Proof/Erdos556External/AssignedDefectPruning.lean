module
import all Erdos556External.AnchorAssignment
import all Erdos556External.DefectPruning
import all Erdos556External.DefectEndpointCleaning

/-! Private #556, Christian Hissibini.
Source small-block absorption: assigned anchor columns have at most one
defect each. Transpose the actual incidence counts, remove witnesses whose
total two-class defect count exceeds d, and retain the real degree bounds.
-/
namespace Erdos556External.AssignedDefectPruning

open Erdos556 CommonNeighbourPools IncidenceCodegrees AnchorAssignment

theorem sum_add {V : Type u} (xs : List V) (r s : V → Nat) :
    (xs.map (fun x => r x+s x)).sum=(xs.map r).sum+(xs.map s).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons]; omega

theorem prune_rank {V : Type u} (xs : List V) (distinct : xs.Nodup)
    (rank : V → Nat) (d removed budget : Nat)
    (total : (xs.map rank).sum ≤ budget) (margin : budget < (removed+1)*(d+1)) :
    ∃ kept : List V,kept.Nodup ∧ kept ⊆ xs ∧ xs.length ≤ kept.length+removed ∧
      ∀ x ∈ kept,rank x ≤ d := by
  let bad := xs.filter (fun x => decide (d < rank x))
  let kept := xs.filter (fun x => decide (rank x ≤ d))
  have count := DefectPruning.heavy_count_budget xs rank d
  change (d+1)*bad.length ≤ _ at count
  have few : bad.length ≤ removed := by
    apply Nat.le_of_not_lt
    intro many
    have lower := Nat.mul_le_mul_left (d+1) (by omega : removed+1 ≤ bad.length)
    rw [Nat.mul_comm (d+1) (removed+1)] at lower
    omega
  have split := List.length_eq_countP_add_countP (fun x => decide (rank x ≤ d)) (l := xs)
  have complement : xs.filter (fun x => decide (¬ decide (rank x ≤ d)=true))=bad := by
    apply List.filter_congr
    intro x _
    simp only [Bool.not_eq_true,decide_eq_false_iff_not,Nat.not_le]
  simp only [List.countP_eq_length_filter] at split
  rw [complement] at split
  change xs.length=kept.length+bad.length at split
  exact ⟨kept,distinct.filter _,(fun _ hx => (List.mem_filter.mp hx).1),by omega,
    fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2⟩

theorem prune_assigned {N : Nat} (vertices family : List (Fin N))
    (verticesDistinct : vertices.Nodup) (familyDistinct : family.Nodup) (three : 3 ≤ family.length)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (red green : Fin 3)
    (palette : ∀ x ∈ vertices,∀ w ∈ family,colour x w=red ∨ colour x w=green)
    (d removed : Nat) (margin : vertices.length < (removed+1)*(d+1)) :
    ∃ kept : List (Fin N),kept.Nodup ∧ kept ⊆ family ∧ family.length ≤ kept.length+removed ∧
      ∀ w ∈ kept,
        (low vertices family colour green).length ≤
          (neighbours (low vertices family colour green) colour red w).length+d ∧
        (low vertices family colour red).length ≤
          (neighbours (low vertices family colour red) colour green w).length+d := by
  let X := low vertices family colour green
  let Y := low vertices family colour red
  let defectR := fun w x => decide (colour w x ≠ red)
  let defectG := fun w x => decide (colour w x ≠ green)
  let rankR := degree X defectR
  let rankG := degree Y defectG
  have xColumns := DefectPruning.sum_at_most_one X
    (fun x => (family.filter (fun w => defectR w x)).length)
    (fun x hx => bad_column_at_most_one vertices family familyDistinct colour symmetric red green palette x hx)
  have yColumns := DefectPruning.sum_at_most_one Y
    (fun x => (family.filter (fun w => defectG w x)).length)
    (fun x hx => bad_column_at_most_one vertices family familyDistinct colour symmetric green red
      (fun x hx w hw => (palette x hx w hw).symm) x hx)
  rw [← row_sum_swap] at xColumns yColumns
  have partition := (three_way_partition vertices family verticesDistinct three colour red green palette).length_eq
  change (X++Y++TwoColourAmbiguity.ambiguous vertices family colour red green).length=vertices.length at partition
  simp only [List.length_append] at partition
  have add := sum_add family rankR rankG
  have total : (family.map (fun w => rankR w+rankG w)).sum ≤ vertices.length := by
    change (family.map rankR).sum ≤ X.length at xColumns
    change (family.map rankG).sum ≤ Y.length at yColumns
    omega
  obtain ⟨kept,distinct,subset,budget,ranks⟩ := prune_rank family familyDistinct (fun w => rankR w+rankG w)
    d removed vertices.length total margin
  refine ⟨kept,distinct,subset,budget,?_⟩
  intro w hw
  have bound := ranks w hw
  have redSplit := DefectEndpointCleaning.degree_defect_sum X colour red w
  have greenSplit := DefectEndpointCleaning.degree_defect_sum Y colour green w
  change (neighbours X colour red w).length+rankR w=X.length at redSplit
  change (neighbours Y colour green w).length+rankG w=Y.length at greenSplit
  change X.length ≤ (neighbours X colour red w).length+d ∧
    Y.length ≤ (neighbours Y colour green w).length+d
  exact ⟨by omega,by omega⟩

#check sum_add
#print axioms sum_add
#check prune_rank
#print axioms prune_rank
#check prune_assigned
#print axioms prune_assigned

end Erdos556External.AssignedDefectPruning
