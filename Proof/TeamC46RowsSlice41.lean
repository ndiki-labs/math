module
import all TeamC46Tables

namespace Erdos556External.TeamC46Data

open TeamC46Rows TeamC46Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_164 : row 23 values degrees links thresholds widths evidence 164=true := by decide +kernel
private theorem row_165 : row 23 values degrees links thresholds widths evidence 165=true := by decide +kernel
private theorem row_166 : row 23 values degrees links thresholds widths evidence 166=true := by decide +kernel
private theorem row_167 : row 23 values degrees links thresholds widths evidence 167=true := by decide +kernel

theorem slice_41 : FiniteBooleanRows.slice 182 4 (row 23 values degrees links thresholds widths evidence) 41=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  change (if 4*41+j<182 then row 23 values degrees links thresholds widths evidence (4*41+j) else true)=true
  rcases cases with rfl|rfl|rfl|rfl
  · rw [show 4*41+0=164 by rfl,ite_eq_left (by decide : 164<182)]
    exact row_164
  · rw [show 4*41+1=165 by rfl,ite_eq_left (by decide : 165<182)]
    exact row_165
  · rw [show 4*41+2=166 by rfl,ite_eq_left (by decide : 166<182)]
    exact row_166
  · rw [show 4*41+3=167 by rfl,ite_eq_left (by decide : 167<182)]
    exact row_167

end Erdos556External.TeamC46Data
