module
import all TeamC42Tables

namespace Erdos556External.TeamC42Data

open TeamC42Rows TeamC42Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_164 : row 21 values degrees links thresholds widths evidence 164=true := by decide +kernel
private theorem row_165 : row 21 values degrees links thresholds widths evidence 165=true := by decide +kernel

theorem slice_41 : FiniteBooleanRows.slice 166 4 (row 21 values degrees links thresholds widths evidence) 41=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  change (if 4*41+j<166 then row 21 values degrees links thresholds widths evidence (4*41+j) else true)=true
  rcases cases with rfl|rfl|rfl|rfl
  · rw [show 4*41+0=164 by rfl,ite_eq_left (by decide : 164<166)]
    exact row_164
  · rw [show 4*41+1=165 by rfl,ite_eq_left (by decide : 165<166)]
    exact row_165
  · rw [show 4*41+2=166 by rfl,ite_eq_right (by decide : ¬166<166)]
  · rw [show 4*41+3=167 by rfl,ite_eq_right (by decide : ¬167<166)]

end Erdos556External.TeamC42Data
