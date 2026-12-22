module
import all TeamC46Tables

namespace Erdos556External.TeamC46Data

open TeamC46Rows TeamC46Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_168 : row 23 values degrees links thresholds widths evidence 168=true := by decide +kernel
private theorem row_169 : row 23 values degrees links thresholds widths evidence 169=true := by decide +kernel
private theorem row_170 : row 23 values degrees links thresholds widths evidence 170=true := by decide +kernel
private theorem row_171 : row 23 values degrees links thresholds widths evidence 171=true := by decide +kernel

theorem slice_42 : FiniteBooleanRows.slice 182 4 (row 23 values degrees links thresholds widths evidence) 42=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  change (if 4*42+j<182 then row 23 values degrees links thresholds widths evidence (4*42+j) else true)=true
  rcases cases with rfl|rfl|rfl|rfl
  · rw [show 4*42+0=168 by rfl,ite_eq_left (by decide : 168<182)]
    exact row_168
  · rw [show 4*42+1=169 by rfl,ite_eq_left (by decide : 169<182)]
    exact row_169
  · rw [show 4*42+2=170 by rfl,ite_eq_left (by decide : 170<182)]
    exact row_170
  · rw [show 4*42+3=171 by rfl,ite_eq_left (by decide : 171<182)]
    exact row_171

end Erdos556External.TeamC46Data
