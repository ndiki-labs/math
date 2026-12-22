module
import all TeamC44Tables

namespace Erdos556External.TeamC44Data

open TeamC44Rows TeamC44Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_112 : row 22 values degrees links thresholds widths evidence 112=true := by decide +kernel
private theorem row_113 : row 22 values degrees links thresholds widths evidence 113=true := by decide +kernel
private theorem row_114 : row 22 values degrees links thresholds widths evidence 114=true := by decide +kernel
private theorem row_115 : row 22 values degrees links thresholds widths evidence 115=true := by decide +kernel

theorem slice_28 : FiniteBooleanRows.slice 174 4 (row 22 values degrees links thresholds widths evidence) 28=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  change (if 4*28+j<174 then row 22 values degrees links thresholds widths evidence (4*28+j) else true)=true
  rcases cases with rfl|rfl|rfl|rfl
  · rw [show 4*28+0=112 by rfl,ite_eq_left (by decide : 112<174)]
    exact row_112
  · rw [show 4*28+1=113 by rfl,ite_eq_left (by decide : 113<174)]
    exact row_113
  · rw [show 4*28+2=114 by rfl,ite_eq_left (by decide : 114<174)]
    exact row_114
  · rw [show 4*28+3=115 by rfl,ite_eq_left (by decide : 115<174)]
    exact row_115

end Erdos556External.TeamC44Data
