module
import all TeamC44Tables

namespace Erdos556External.TeamC44Data

open TeamC44Rows TeamC44Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_120 : row 22 values degrees links thresholds widths evidence 120=true := by decide +kernel
private theorem row_121 : row 22 values degrees links thresholds widths evidence 121=true := by decide +kernel
private theorem row_122 : row 22 values degrees links thresholds widths evidence 122=true := by decide +kernel
private theorem row_123 : row 22 values degrees links thresholds widths evidence 123=true := by decide +kernel

theorem slice_30 : FiniteBooleanRows.slice 174 4 (row 22 values degrees links thresholds widths evidence) 30=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  change (if 4*30+j<174 then row 22 values degrees links thresholds widths evidence (4*30+j) else true)=true
  rcases cases with rfl|rfl|rfl|rfl
  · rw [show 4*30+0=120 by rfl,ite_eq_left (by decide : 120<174)]
    exact row_120
  · rw [show 4*30+1=121 by rfl,ite_eq_left (by decide : 121<174)]
    exact row_121
  · rw [show 4*30+2=122 by rfl,ite_eq_left (by decide : 122<174)]
    exact row_122
  · rw [show 4*30+3=123 by rfl,ite_eq_left (by decide : 123<174)]
    exact row_123

end Erdos556External.TeamC44Data
