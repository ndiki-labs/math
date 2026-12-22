module
import all TeamC44Tables

namespace Erdos556External.TeamC44Data

open TeamC44Rows TeamC44Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_172 : row 22 values degrees links thresholds widths evidence 172=true := by decide +kernel
private theorem row_173 : row 22 values degrees links thresholds widths evidence 173=true := by decide +kernel

theorem slice_43 : FiniteBooleanRows.slice 174 4 (row 22 values degrees links thresholds widths evidence) 43=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  change (if 4*43+j<174 then row 22 values degrees links thresholds widths evidence (4*43+j) else true)=true
  rcases cases with rfl|rfl|rfl|rfl
  · rw [show 4*43+0=172 by rfl,ite_eq_left (by decide : 172<174)]
    exact row_172
  · rw [show 4*43+1=173 by rfl,ite_eq_left (by decide : 173<174)]
    exact row_173
  · rw [show 4*43+2=174 by rfl,ite_eq_right (by decide : ¬174<174)]
  · rw [show 4*43+3=175 by rfl,ite_eq_right (by decide : ¬175<174)]

end Erdos556External.TeamC44Data
