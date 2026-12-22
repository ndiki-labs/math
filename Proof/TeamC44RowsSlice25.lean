module
import all TeamC44Tables

namespace Erdos556External.TeamC44Data

open TeamC44Rows TeamC44Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_100 : row 22 values degrees links thresholds widths evidence 100=true := by decide +kernel
private theorem row_101 : row 22 values degrees links thresholds widths evidence 101=true := by decide +kernel
private theorem row_102 : row 22 values degrees links thresholds widths evidence 102=true := by decide +kernel
private theorem row_103 : row 22 values degrees links thresholds widths evidence 103=true := by decide +kernel

theorem slice_25 : FiniteBooleanRows.slice 174 4 (row 22 values degrees links thresholds widths evidence) 25=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  change (if 4*25+j<174 then row 22 values degrees links thresholds widths evidence (4*25+j) else true)=true
  rcases cases with rfl|rfl|rfl|rfl
  · rw [show 4*25+0=100 by rfl,ite_eq_left (by decide : 100<174)]
    exact row_100
  · rw [show 4*25+1=101 by rfl,ite_eq_left (by decide : 101<174)]
    exact row_101
  · rw [show 4*25+2=102 by rfl,ite_eq_left (by decide : 102<174)]
    exact row_102
  · rw [show 4*25+3=103 by rfl,ite_eq_left (by decide : 103<174)]
    exact row_103

end Erdos556External.TeamC44Data
