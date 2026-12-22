module
import all TeamC42Tables

namespace Erdos556External.TeamC42Data

open TeamC42Rows TeamC42Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_160 : row 21 values degrees links thresholds widths evidence 160=true := by decide +kernel
private theorem row_161 : row 21 values degrees links thresholds widths evidence 161=true := by decide +kernel
private theorem row_162 : row 21 values degrees links thresholds widths evidence 162=true := by decide +kernel
private theorem row_163 : row 21 values degrees links thresholds widths evidence 163=true := by decide +kernel

theorem slice_40 : FiniteBooleanRows.slice 166 4 (row 21 values degrees links thresholds widths evidence) 40=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  change (if 4*40+j<166 then row 21 values degrees links thresholds widths evidence (4*40+j) else true)=true
  rcases cases with rfl|rfl|rfl|rfl
  · rw [show 4*40+0=160 by rfl,ite_eq_left (by decide : 160<166)]
    exact row_160
  · rw [show 4*40+1=161 by rfl,ite_eq_left (by decide : 161<166)]
    exact row_161
  · rw [show 4*40+2=162 by rfl,ite_eq_left (by decide : 162<166)]
    exact row_162
  · rw [show 4*40+3=163 by rfl,ite_eq_left (by decide : 163<166)]
    exact row_163

end Erdos556External.TeamC42Data
