module
import all Erdos556External.DefectPruning
import all Erdos556External.DefectEndpointCleaning

/-! Private #556, Christian Hissibini.
r85 opposed reserves, one large block: delete anchors with more than
one quarter of the witness family missing. Actual incidence counting
bounds the deletion by24 from six defects per witness; pairs of retained
anchors have at least half the actual witnesses in common.
-/
namespace Erdos556External.QuarterDefectCleaning

open Erdos556 CommonNeighbourPools IncidenceCodegrees

theorem bounded_sum {V : Type u} (xs : List V) (rank : V → Nat) (d : Nat)
    (bound : ∀ x ∈ xs,rank x ≤ d) : (xs.map rank).sum ≤ d*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have first := bound x (by simp)
    have tail := ih (fun y hy => bound y (List.mem_cons_of_mem x hy))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

theorem clean_quarter {N : Nat} (anchors witnesses : List (Fin N))
    (anchorDistinct : anchors.Nodup) (colour : EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (few : ∀ w ∈ witnesses,anchors.length ≤ (neighbours anchors colour c w).length+6) :
    ∃ kept : List (Fin N),kept.Nodup ∧ kept ⊆ anchors ∧ anchors.length ≤ kept.length+24 ∧
      ∀ a ∈ kept,∀ b ∈ kept,witnesses.length/2 ≤ (common witnesses colour c a b).length := by
  let defect := fun w a => decide (colour w a ≠ c)
  have perWitness : ∀ w ∈ witnesses,degree anchors defect w ≤ 6 := by
    intro w hw
    have split := DefectEndpointCleaning.degree_defect_sum anchors colour c w
    have bound := few w hw
    change (neighbours anchors colour c w).length+degree anchors defect w=anchors.length at split
    omega
  have total := bounded_sum witnesses (degree anchors defect) 6 perWitness
  rw [row_sum_swap] at total
  let h := witnesses.length/4
  let bad := anchors.filter (fun a => decide (h < (witnesses.filter (fun w => defect w a)).length))
  have heavy := DefectPruning.heavy_count_budget anchors
    (fun a => (witnesses.filter (fun w => defect w a)).length) h
  change (h+1)*bad.length ≤ _ at heavy
  have badBound : bad.length ≤ 24 := by
    apply Nat.le_of_not_lt
    intro tooMany
    have lower := Nat.mul_le_mul_left (h+1) (by omega : 25 ≤ bad.length)
    have quarter : witnesses.length < 4*(h+1) := by dsimp [h]; omega
    omega
  let kept := anchors.filter (fun a => decide ((witnesses.filter (fun w => defect w a)).length ≤ h))
  have split := List.length_eq_countP_add_countP
    (fun a => decide ((witnesses.filter (fun w => defect w a)).length ≤ h)) (l := anchors)
  have complement : anchors.filter (fun a => decide (¬ decide ((witnesses.filter (fun w => defect w a)).length ≤ h)=true))=bad := by
    apply List.filter_congr
    intro a _
    simp only [Bool.not_eq_true,decide_eq_false_iff_not,Nat.not_le]
  simp only [List.countP_eq_length_filter] at split
  rw [complement] at split
  change anchors.length=kept.length+bad.length at split
  refine ⟨kept,anchorDistinct.filter _,(fun _ ha => (List.mem_filter.mp ha).1),by omega,?_⟩
  intro a ha b hb
  have aDefect : (witnesses.filter (fun w => defect w a)).length ≤ h :=
    of_decide_eq_true (List.mem_filter.mp ha).2
  have bDefect : (witnesses.filter (fun w => defect w b)).length ≤ h :=
    of_decide_eq_true (List.mem_filter.mp hb).2
  have aSame : witnesses.filter (fun w => defect w a)=witnesses.filter (fun w => decide (colour a w ≠ c)) := by
    apply List.filter_congr
    intro w _
    simp only [defect,symmetric w a]
  have bSame : witnesses.filter (fun w => defect w b)=witnesses.filter (fun w => decide (colour b w ≠ c)) := by
    apply List.filter_congr
    intro w _
    simp only [defect,symmetric w b]
  rw [aSame] at aDefect
  rw [bSame] at bDefect
  have aDegree := DefectEndpointCleaning.degree_defect_sum witnesses colour c a
  have bDegree := DefectEndpointCleaning.degree_defect_sum witnesses colour c b
  have overlap := degree_intersection witnesses colour c a b
  dsimp only [h] at aDefect bDefect
  omega

#check bounded_sum
#print axioms bounded_sum
#check clean_quarter
#print axioms clean_quarter

end Erdos556External.QuarterDefectCleaning
