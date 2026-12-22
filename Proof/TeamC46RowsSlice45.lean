module
import all TeamC46Tables

namespace Erdos556External.TeamC46Data

open TeamC46Rows TeamC46Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_180 : row 23 values degrees links thresholds widths evidence 180=true := by decide +kernel
private theorem row_181 : row 23 values degrees links thresholds widths evidence 181=true := by decide +kernel

theorem slice_45 : FiniteBooleanRows.slice 182 4 (row 23 values degrees links thresholds widths evidence) 45=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  change (if 4*45+j<182 then row 23 values degrees links thresholds widths evidence (4*45+j) else true)=true
  rcases cases with rfl|rfl|rfl|rfl
  · rw [show 4*45+0=180 by rfl,ite_eq_left (by decide : 180<182)]
    exact row_180
  · rw [show 4*45+1=181 by rfl,ite_eq_left (by decide : 181<182)]
    exact row_181
  · rw [show 4*45+2=182 by rfl,ite_eq_right (by decide : ¬182<182)]
  · rw [show 4*45+3=183 by rfl,ite_eq_right (by decide : ¬183<182)]

end Erdos556External.TeamC46Data
