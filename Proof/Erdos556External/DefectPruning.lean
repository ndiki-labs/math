module
import all Erdos556.IncidenceCodegrees
import all Erdos556External.LowOppositeClique

/-! Private #556, Christian Hissibini.
r85 parity recruitment, x=|X| and h=floor((x-m+1)/2).
At most three witnesses have more than h actual green defects when each
anchor has at most one. The remaining witnesses have real red codegree
at least m-1 on the full anchor set. No witness table is postulated.
-/
namespace Erdos556External.DefectPruning

open Erdos556 CommonNeighbourPools IncidenceCodegrees

theorem sum_at_most_one (xs : List V) (rank : V → Nat)
    (small : ∀ x ∈ xs,rank x ≤ 1) : (xs.map rank).sum ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := small x (by simp)
    have tail := ih (fun y hy => small y (List.mem_cons_of_mem x hy))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem heavy_count_budget (xs : List V) (rank : V → Nat) (h : Nat) :
    (h+1)*(xs.filter (fun x => decide (h < rank x))).length ≤ (xs.map rank).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases heavy : h < rank x
    · simp only [List.filter_cons,heavy,decide_true,ite_true,List.length_cons,
        List.map_cons,List.sum_cons,Nat.mul_succ]
      omega
    · simp only [List.filter_cons,heavy,decide_false,Bool.false_eq_true,ite_false,List.map_cons,List.sum_cons]
      omega

theorem prune_three {A : Type u} {V : Type v} (anchors : List A) (ws : List V)
    (defect : V → A → Bool) (h : Nat)
    (atMostOne : ∀ a ∈ anchors,(ws.filter (fun w => defect w a)).length ≤ 1)
    (margin : anchors.length < 4*(h+1)) :
    let kept := ws.filter (fun w => decide (degree anchors defect w ≤ h))
    ws.length ≤ kept.length+3 ∧ ∀ w ∈ kept,degree anchors defect w ≤ h := by
  have total := sum_at_most_one anchors (fun a => (ws.filter (fun w => defect w a)).length) atMostOne
  rw [← row_sum_swap] at total
  let bad := ws.filter (fun w => decide (h < degree anchors defect w))
  have count := heavy_count_budget ws (degree anchors defect) h
  have few : bad.length ≤ 3 := by
    apply Nat.le_of_not_lt
    intro many
    have four := Nat.mul_le_mul_left (h+1) (by omega : 4 ≤ bad.length)
    change (h+1)*bad.length ≤ _ at count
    omega
  have split := List.length_eq_countP_add_countP (fun w => decide (degree anchors defect w ≤ h)) (l := ws)
  have complement : ws.filter (fun w => decide (¬ decide (degree anchors defect w ≤ h)=true))=bad := by
    apply List.filter_congr
    intro w _
    by_cases small : degree anchors defect w ≤ h
    · have notHeavy : ¬ h < degree anchors defect w := by omega
      simp [small,notHeavy]
    · have heavy : h < degree anchors defect w := by omega
      simp [small,heavy]
  simp only [List.countP_eq_length_filter] at split
  rw [complement] at split
  refine ⟨by omega,?_⟩
  intro w hw
  exact of_decide_eq_true (List.mem_filter.mp hw).2

theorem half_budget (x m : Nat) (two : 2 ≤ m) (large : 2*m-2 < x) :
    x < 4*((x+1-m)/2+1) ∧ 2*((x+1-m)/2)+(m-1) ≤ x := by
  omega

theorem prune_green_defects {N m : Nat} (two : 2 ≤ m)
    (anchors ws : List (Fin N)) (wsDistinct : ws.Nodup)
    (manyAnchors : 2*m-2 < anchors.length) (manyWitnesses : m+3 ≤ ws.length)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green : Fin 3)
    (palette : ∀ w ∈ ws,∀ a ∈ anchors,colour w a=red ∨ colour w a=green)
    (few : ∀ a ∈ anchors,(neighbours ws colour green a).length ≤ 1) :
    ∃ kept : List (Fin N),kept.Nodup ∧ kept ⊆ ws ∧ m ≤ kept.length ∧
      ∀ u ∈ kept,∀ v ∈ kept,u ≠ v →
        m-1 ≤ (common anchors colour red u v).length := by
  let h := (anchors.length+1-m)/2
  let defect := fun w a => decide (colour w a=green)
  have arithmetic := half_budget anchors.length m two manyAnchors
  have one : ∀ a ∈ anchors,(ws.filter (fun w => defect w a)).length ≤ 1 := by
    intro a ha
    have same : ws.filter (fun w => defect w a)=neighbours ws colour green a := by
      apply List.filter_congr
      intro w _
      dsimp [defect]
      rw [symmetric w a]
    rw [same]
    exact few a ha
  have pruned := prune_three anchors ws defect h one arithmetic.1
  let kept := ws.filter (fun w => decide (degree anchors defect w ≤ h))
  change ws.length ≤ kept.length+3 ∧ (∀ w ∈ kept,degree anchors defect w ≤ h) at pruned
  have subset : kept ⊆ ws := fun _ hw => (List.mem_filter.mp hw).1
  refine ⟨kept,wsDistinct.filter _,subset,by change m ≤ kept.length; omega,?_⟩
  intro u hu v hv _
  have fewU : (neighbours anchors colour green u).length ≤ h := pruned.2 u hu
  have fewV : (neighbours anchors colour green v).length ≤ h := pruned.2 v hv
  have coverU := LowOppositeClique.palette_degree_cover anchors colour red green u (palette u (subset hu))
  have coverV := LowOppositeClique.palette_degree_cover anchors colour red green v (palette v (subset hv))
  have overlap := degree_intersection anchors colour red u v
  change anchors.length < 4*(h+1) ∧ 2*h+(m-1) ≤ anchors.length at arithmetic
  omega

#check prune_three
#print axioms prune_three
#check half_budget
#print axioms half_budget
#check prune_green_defects
#print axioms prune_green_defects

end Erdos556External.DefectPruning
