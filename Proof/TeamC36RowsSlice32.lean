module
import all TeamC36Tables

namespace Erdos556External.TeamC36Data

open TeamC36Rows TeamC36Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_128 : row 18 values degrees links thresholds widths evidence 128=true := by decide +kernel
private theorem row_129 : row 18 values degrees links thresholds widths evidence 129=true := by decide +kernel
private theorem row_130 : row 18 values degrees links thresholds widths evidence 130=true := by decide +kernel
private theorem row_131 : row 18 values degrees links thresholds widths evidence 131=true := by decide +kernel

theorem slice_32 : FiniteBooleanRows.slice 142 4 (row 18 values degrees links thresholds widths evidence) 32=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  change (if 4*32+j<142 then row 18 values degrees links thresholds widths evidence (4*32+j) else true)=true
  rcases cases with rfl|rfl|rfl|rfl
  · rw [show 4*32+0=128 by rfl,ite_eq_left (by decide : 128<142)]
    exact row_128
  · rw [show 4*32+1=129 by rfl,ite_eq_left (by decide : 129<142)]
    exact row_129
  · rw [show 4*32+2=130 by rfl,ite_eq_left (by decide : 130<142)]
    exact row_130
  · rw [show 4*32+3=131 by rfl,ite_eq_left (by decide : 131<142)]
    exact row_131

end Erdos556External.TeamC36Data
