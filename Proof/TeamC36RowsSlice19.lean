module
import all TeamC36Tables

namespace Erdos556External.TeamC36Data

open TeamC36Rows TeamC36Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_76 : row 18 values degrees links thresholds widths evidence 76=true := by decide +kernel
private theorem row_77 : row 18 values degrees links thresholds widths evidence 77=true := by decide +kernel
private theorem row_78 : row 18 values degrees links thresholds widths evidence 78=true := by decide +kernel
private theorem row_79 : row 18 values degrees links thresholds widths evidence 79=true := by decide +kernel

theorem slice_19 : FiniteBooleanRows.slice 142 4 (row 18 values degrees links thresholds widths evidence) 19=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  change (if 4*19+j<142 then row 18 values degrees links thresholds widths evidence (4*19+j) else true)=true
  rcases cases with rfl|rfl|rfl|rfl
  · rw [show 4*19+0=76 by rfl,ite_eq_left (by decide : 76<142)]
    exact row_76
  · rw [show 4*19+1=77 by rfl,ite_eq_left (by decide : 77<142)]
    exact row_77
  · rw [show 4*19+2=78 by rfl,ite_eq_left (by decide : 78<142)]
    exact row_78
  · rw [show 4*19+3=79 by rfl,ite_eq_left (by decide : 79<142)]
    exact row_79

end Erdos556External.TeamC36Data
