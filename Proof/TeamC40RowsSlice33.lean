module
import all TeamC40Tables

namespace Erdos556External.TeamC40Data

open TeamC40Rows TeamC40Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_132 : row 20 values degrees links thresholds widths evidence 132=true := by decide +kernel
private theorem row_133 : row 20 values degrees links thresholds widths evidence 133=true := by decide +kernel
private theorem row_134 : row 20 values degrees links thresholds widths evidence 134=true := by decide +kernel
private theorem row_135 : row 20 values degrees links thresholds widths evidence 135=true := by decide +kernel

theorem slice_33 : FiniteBooleanRows.slice 158 4 (row 20 values degrees links thresholds widths evidence) 33=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  change (if 4*33+j<158 then row 20 values degrees links thresholds widths evidence (4*33+j) else true)=true
  rcases cases with rfl|rfl|rfl|rfl
  · rw [show 4*33+0=132 by rfl,ite_eq_left (by decide : 132<158)]
    exact row_132
  · rw [show 4*33+1=133 by rfl,ite_eq_left (by decide : 133<158)]
    exact row_133
  · rw [show 4*33+2=134 by rfl,ite_eq_left (by decide : 134<158)]
    exact row_134
  · rw [show 4*33+3=135 by rfl,ite_eq_left (by decide : 135<158)]
    exact row_135

end Erdos556External.TeamC40Data
