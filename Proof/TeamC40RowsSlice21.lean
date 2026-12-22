module
import all TeamC40Tables

namespace Erdos556External.TeamC40Data

open TeamC40Rows TeamC40Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_84 : row 20 values degrees links thresholds widths evidence 84=true := by decide +kernel
private theorem row_85 : row 20 values degrees links thresholds widths evidence 85=true := by decide +kernel
private theorem row_86 : row 20 values degrees links thresholds widths evidence 86=true := by decide +kernel
private theorem row_87 : row 20 values degrees links thresholds widths evidence 87=true := by decide +kernel

theorem slice_21 : FiniteBooleanRows.slice 158 4 (row 20 values degrees links thresholds widths evidence) 21=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  change (if 4*21+j<158 then row 20 values degrees links thresholds widths evidence (4*21+j) else true)=true
  rcases cases with rfl|rfl|rfl|rfl
  · rw [show 4*21+0=84 by rfl,ite_eq_left (by decide : 84<158)]
    exact row_84
  · rw [show 4*21+1=85 by rfl,ite_eq_left (by decide : 85<158)]
    exact row_85
  · rw [show 4*21+2=86 by rfl,ite_eq_left (by decide : 86<158)]
    exact row_86
  · rw [show 4*21+3=87 by rfl,ite_eq_left (by decide : 87<158)]
    exact row_87

end Erdos556External.TeamC40Data
