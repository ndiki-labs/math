module
import all C13PentagonEdgeWindow0
import all C13PentagonEdgeWindow1
import all C13PentagonEdgeWindow2
import all C13PentagonEdgeWindow3
import all C13PentagonEdgeWindow4
import all C13PentagonEdgeWindow5
import all C13PentagonEdgeWindow6
import all C13PentagonEdgeWindow7
import all C13PentagonEdgeWindow8
import all C13PentagonEdgeWindowBits

/-! Christian Hissibini, private. Check the needed edge windows on
terminal paths of twenty and twenty-four vertices. -/
namespace Erdos556External.C13PentagonEdgeWindowsChecked

open C13PentagonMotifWindows (Certificate cap schedule)
open C13PentagonEdgeWindowBits (search bound)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def patterns : List (List Nat × Nat) := [([0, 1, 2, 8, 9],8),([0, 1, 2, 8, 10],8),([0, 1, 2, 9, 10],8),([0, 1, 3, 9, 11],7),([0, 1, 7, 8, 9],8),([0, 1, 7, 9],6),([0, 1, 8, 9, 10],8),([0, 2, 4, 6, 8],7),([0, 2, 7, 9, 11],8)]

private theorem w0 : search [0, 1, 2, 8, 9] 13=false := C13PentagonEdgeWindow0.checked
private theorem w1 : search [0, 1, 2, 8, 10] 13=false := C13PentagonEdgeWindow1.checked
private theorem w2 : search [0, 1, 2, 9, 10] 13=false := C13PentagonEdgeWindow2.checked
private theorem w3 : search [0, 1, 3, 9, 11] 14=false := C13PentagonEdgeWindow3.checked
private theorem w4 : search [0, 1, 7, 8, 9] 13=false := C13PentagonEdgeWindow4.checked
private theorem w5 : search [0, 1, 7, 9] 11=false := C13PentagonEdgeWindow5.checked
private theorem w6 : search [0, 1, 8, 9, 10] 13=false := C13PentagonEdgeWindow6.checked
private theorem w7 : search [0, 2, 4, 6, 8] 14=false := C13PentagonEdgeWindow7.checked
private theorem w8 : search [0, 2, 7, 9, 11] 13=false := C13PentagonEdgeWindow8.checked

private theorem tested : patterns.all (fun w=> !(search w.1 (4*w.1.length-w.2+1)))=true := by
  simp [patterns,w0,w1,w2,w3,w4,w5,w6,w7,w8]

private theorem data_checked : ∀ i : Fin 12,
    let q := i.val+18
    let pack := schedule 1 q
    decide ((pack.flatMap Prod.fst).Nodup)=true ∧
    pack.all (fun w => decide ((∀ x∈w.1,x<q) ∧ w.1.Pairwise (·<·) ∧
      w.2≤4*w.1.length) &&
      patterns.contains (w.1.map (·-w.1.headD 0),w.2))=true := by
  decide +kernel

theorem certified (q : Nat) (lo : 18≤q) (hi : q≤29) : Certificate 1 q := by
  obtain ⟨once,h⟩ := data_checked ⟨q-18,by omega⟩
  have eq : q-18+18=q := by omega
  change decide (((schedule 1 (q-18+18)).flatMap Prod.fst).Nodup)=true at once
  change (schedule 1 (q-18+18)).all (fun w=>decide ((∀ x∈w.1,x<q-18+18) ∧
    w.1.Pairwise (·<·) ∧ w.2≤4*w.1.length) && patterns.contains (w.1.map (·-w.1.headD 0),w.2))=true at h
  rw [eq] at once h
  have row (w : List Nat × Nat) (hw : w∈schedule 1 q) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h w hw)
  refine ⟨of_decide_eq_true once,fun w hw=>of_decide_eq_true (row w hw).1,?_⟩
  intro w hw labels permit
  have here := List.contains_iff_mem.mp (row w hw).2
  have fail := (Bool.not_eq_true' _).mp (List.all_eq_true.mp tested _ here)
  exact bound _ _ permit _ (by simpa only [List.length_map,show cap (1 : Fin 2)=4 from rfl] using fail)

#print axioms certified
end Erdos556External.C13PentagonEdgeWindowsChecked
