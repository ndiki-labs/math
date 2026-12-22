module
import all C13Order47FiveFifteenNumbers

namespace Erdos556External.C13Order47FiveFifteenNumbers
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def rows (m : Nat) : Bool :=
  (List.range (m+1)).all fun h => if h=1 then true else
    (List.range (27-m)).all fun u => decide (Row m h u)

private theorem rows_certified (m : Fin 27) : rows m.val=true := by
  fin_cases m <;> simp only [rows,Row,score,exteriorCap,SimpleGraph.turanNumber_eq] <;> decide +kernel

theorem checked (m : Fin 27) (h : Fin (m.val+1)) (u : Fin (27-m.val))
    (apart : h.val≠1) : Row m.val h.val u.val := by
  have row := List.all_eq_true.mp (rows_certified m) h.val (List.mem_range.mpr h.isLt)
  rw [if_neg apart] at row
  exact of_decide_eq_true (List.all_eq_true.mp row u.val (List.mem_range.mpr u.isLt))


#print axioms checked
end Erdos556External.C13Order47FiveFifteenNumbers
