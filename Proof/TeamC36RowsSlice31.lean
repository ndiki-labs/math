module
import all TeamC36Tables

namespace Erdos556External.TeamC36Data

open TeamC36Rows TeamC36Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_124 : row 18 values degrees links thresholds widths evidence 124=true := by decide +kernel
private theorem row_125 : row 18 values degrees links thresholds widths evidence 125=true := by decide +kernel
private theorem row_126 : row 18 values degrees links thresholds widths evidence 126=true := by decide +kernel
private theorem row_127 : row 18 values degrees links thresholds widths evidence 127=true := by decide +kernel

theorem slice_31 : FiniteBooleanRows.slice 142 4 (row 18 values degrees links thresholds widths evidence) 31=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  change (if 4*31+j<142 then row 18 values degrees links thresholds widths evidence (4*31+j) else true)=true
  rcases cases with rfl|rfl|rfl|rfl
  · rw [show 4*31+0=124 by rfl,ite_eq_left (by decide : 124<142)]
    exact row_124
  · rw [show 4*31+1=125 by rfl,ite_eq_left (by decide : 125<142)]
    exact row_125
  · rw [show 4*31+2=126 by rfl,ite_eq_left (by decide : 126<142)]
    exact row_126
  · rw [show 4*31+3=127 by rfl,ite_eq_left (by decide : 127<142)]
    exact row_127

end Erdos556External.TeamC36Data
