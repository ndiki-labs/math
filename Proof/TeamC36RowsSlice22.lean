module
import all TeamC36Tables

namespace Erdos556External.TeamC36Data

open TeamC36Rows TeamC36Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_88 : row 18 values degrees links thresholds widths evidence 88=true := by decide +kernel
private theorem row_89 : row 18 values degrees links thresholds widths evidence 89=true := by decide +kernel
private theorem row_90 : row 18 values degrees links thresholds widths evidence 90=true := by decide +kernel
private theorem row_91 : row 18 values degrees links thresholds widths evidence 91=true := by decide +kernel

theorem slice_22 : FiniteBooleanRows.slice 142 4 (row 18 values degrees links thresholds widths evidence) 22=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  change (if 4*22+j<142 then row 18 values degrees links thresholds widths evidence (4*22+j) else true)=true
  rcases cases with rfl|rfl|rfl|rfl
  · rw [show 4*22+0=88 by rfl,ite_eq_left (by decide : 88<142)]
    exact row_88
  · rw [show 4*22+1=89 by rfl,ite_eq_left (by decide : 89<142)]
    exact row_89
  · rw [show 4*22+2=90 by rfl,ite_eq_left (by decide : 90<142)]
    exact row_90
  · rw [show 4*22+3=91 by rfl,ite_eq_left (by decide : 91<142)]
    exact row_91

end Erdos556External.TeamC36Data
