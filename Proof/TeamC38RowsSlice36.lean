module
import all TeamC38Tables

namespace Erdos556External.TeamC38Data

open TeamC38Rows TeamC38Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_144 : row 19 values degrees links thresholds widths evidence 144=true := by decide +kernel
private theorem row_145 : row 19 values degrees links thresholds widths evidence 145=true := by decide +kernel
private theorem row_146 : row 19 values degrees links thresholds widths evidence 146=true := by decide +kernel
private theorem row_147 : row 19 values degrees links thresholds widths evidence 147=true := by decide +kernel

theorem slice_36 : FiniteBooleanRows.slice 150 4 (row 19 values degrees links thresholds widths evidence) 36=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  change (if 4*36+j<150 then row 19 values degrees links thresholds widths evidence (4*36+j) else true)=true
  rcases cases with rfl|rfl|rfl|rfl
  · rw [show 4*36+0=144 by rfl,ite_eq_left (by decide : 144<150)]
    exact row_144
  · rw [show 4*36+1=145 by rfl,ite_eq_left (by decide : 145<150)]
    exact row_145
  · rw [show 4*36+2=146 by rfl,ite_eq_left (by decide : 146<150)]
    exact row_146
  · rw [show 4*36+3=147 by rfl,ite_eq_left (by decide : 147<150)]
    exact row_147

end Erdos556External.TeamC38Data
