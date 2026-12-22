module
import all TeamC44Tables

namespace Erdos556External.TeamC44Data

open TeamC44Rows TeamC44Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_148 : row 22 values degrees links thresholds widths evidence 148=true := by decide +kernel
private theorem row_149 : row 22 values degrees links thresholds widths evidence 149=true := by decide +kernel
private theorem row_150 : row 22 values degrees links thresholds widths evidence 150=true := by decide +kernel
private theorem row_151 : row 22 values degrees links thresholds widths evidence 151=true := by decide +kernel

theorem slice_37 : FiniteBooleanRows.slice 174 4 (row 22 values degrees links thresholds widths evidence) 37=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  change (if 4*37+j<174 then row 22 values degrees links thresholds widths evidence (4*37+j) else true)=true
  rcases cases with rfl|rfl|rfl|rfl
  · rw [show 4*37+0=148 by rfl,ite_eq_left (by decide : 148<174)]
    exact row_148
  · rw [show 4*37+1=149 by rfl,ite_eq_left (by decide : 149<174)]
    exact row_149
  · rw [show 4*37+2=150 by rfl,ite_eq_left (by decide : 150<174)]
    exact row_150
  · rw [show 4*37+3=151 by rfl,ite_eq_left (by decide : 151<174)]
    exact row_151

end Erdos556External.TeamC44Data
