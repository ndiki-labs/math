module
import all TeamC46Tables

namespace Erdos556External.TeamC46Data

open TeamC46Rows TeamC46Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_144 : row 23 values degrees links thresholds widths evidence 144=true := by decide +kernel
private theorem row_145 : row 23 values degrees links thresholds widths evidence 145=true := by decide +kernel
private theorem row_146 : row 23 values degrees links thresholds widths evidence 146=true := by decide +kernel
private theorem row_147 : row 23 values degrees links thresholds widths evidence 147=true := by decide +kernel

theorem slice_36 : FiniteBooleanRows.slice 182 4 (row 23 values degrees links thresholds widths evidence) 36=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  change (if 4*36+j<182 then row 23 values degrees links thresholds widths evidence (4*36+j) else true)=true
  rcases cases with rfl|rfl|rfl|rfl
  · rw [show 4*36+0=144 by rfl,ite_eq_left (by decide : 144<182)]
    exact row_144
  · rw [show 4*36+1=145 by rfl,ite_eq_left (by decide : 145<182)]
    exact row_145
  · rw [show 4*36+2=146 by rfl,ite_eq_left (by decide : 146<182)]
    exact row_146
  · rw [show 4*36+3=147 by rfl,ite_eq_left (by decide : 147<182)]
    exact row_147

end Erdos556External.TeamC46Data
