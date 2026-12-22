module
import all TeamC36Tables

namespace Erdos556External.TeamC36Data

open TeamC36Rows TeamC36Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_72 : row 18 values degrees links thresholds widths evidence 72=true := by decide +kernel
private theorem row_73 : row 18 values degrees links thresholds widths evidence 73=true := by decide +kernel
private theorem row_74 : row 18 values degrees links thresholds widths evidence 74=true := by decide +kernel
private theorem row_75 : row 18 values degrees links thresholds widths evidence 75=true := by decide +kernel

theorem slice_18 : FiniteBooleanRows.slice 142 4 (row 18 values degrees links thresholds widths evidence) 18=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  change (if 4*18+j<142 then row 18 values degrees links thresholds widths evidence (4*18+j) else true)=true
  rcases cases with rfl|rfl|rfl|rfl
  · rw [show 4*18+0=72 by rfl,ite_eq_left (by decide : 72<142)]
    exact row_72
  · rw [show 4*18+1=73 by rfl,ite_eq_left (by decide : 73<142)]
    exact row_73
  · rw [show 4*18+2=74 by rfl,ite_eq_left (by decide : 74<142)]
    exact row_74
  · rw [show 4*18+3=75 by rfl,ite_eq_left (by decide : 75<142)]
    exact row_75

end Erdos556External.TeamC36Data
