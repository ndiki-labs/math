module
import all TeamC44Tables

namespace Erdos556External.TeamC44Data

open TeamC44Rows TeamC44Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_168 : row 22 values degrees links thresholds widths evidence 168=true := by decide +kernel
private theorem row_169 : row 22 values degrees links thresholds widths evidence 169=true := by decide +kernel
private theorem row_170 : row 22 values degrees links thresholds widths evidence 170=true := by decide +kernel
private theorem row_171 : row 22 values degrees links thresholds widths evidence 171=true := by decide +kernel

theorem slice_42 : FiniteBooleanRows.slice 174 4 (row 22 values degrees links thresholds widths evidence) 42=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  change (if 4*42+j<174 then row 22 values degrees links thresholds widths evidence (4*42+j) else true)=true
  rcases cases with rfl|rfl|rfl|rfl
  · rw [show 4*42+0=168 by rfl,ite_eq_left (by decide : 168<174)]
    exact row_168
  · rw [show 4*42+1=169 by rfl,ite_eq_left (by decide : 169<174)]
    exact row_169
  · rw [show 4*42+2=170 by rfl,ite_eq_left (by decide : 170<174)]
    exact row_170
  · rw [show 4*42+3=171 by rfl,ite_eq_left (by decide : 171<174)]
    exact row_171

end Erdos556External.TeamC44Data
