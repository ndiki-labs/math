module
import all TeamC46Tables

namespace Erdos556External.TeamC46Data

open TeamC46Rows TeamC46Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_156 : row 23 values degrees links thresholds widths evidence 156=true := by decide +kernel
private theorem row_157 : row 23 values degrees links thresholds widths evidence 157=true := by decide +kernel
private theorem row_158 : row 23 values degrees links thresholds widths evidence 158=true := by decide +kernel
private theorem row_159 : row 23 values degrees links thresholds widths evidence 159=true := by decide +kernel

theorem slice_39 : FiniteBooleanRows.slice 182 4 (row 23 values degrees links thresholds widths evidence) 39=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  change (if 4*39+j<182 then row 23 values degrees links thresholds widths evidence (4*39+j) else true)=true
  rcases cases with rfl|rfl|rfl|rfl
  · rw [show 4*39+0=156 by rfl,ite_eq_left (by decide : 156<182)]
    exact row_156
  · rw [show 4*39+1=157 by rfl,ite_eq_left (by decide : 157<182)]
    exact row_157
  · rw [show 4*39+2=158 by rfl,ite_eq_left (by decide : 158<182)]
    exact row_158
  · rw [show 4*39+3=159 by rfl,ite_eq_left (by decide : 159<182)]
    exact row_159

end Erdos556External.TeamC46Data
