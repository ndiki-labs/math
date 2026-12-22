module
import all TeamC46Tables

namespace Erdos556External.TeamC46Data

open TeamC46Rows TeamC46Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_176 : row 23 values degrees links thresholds widths evidence 176=true := by decide +kernel
private theorem row_177 : row 23 values degrees links thresholds widths evidence 177=true := by decide +kernel
private theorem row_178 : row 23 values degrees links thresholds widths evidence 178=true := by decide +kernel
private theorem row_179 : row 23 values degrees links thresholds widths evidence 179=true := by decide +kernel

theorem slice_44 : FiniteBooleanRows.slice 182 4 (row 23 values degrees links thresholds widths evidence) 44=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  change (if 4*44+j<182 then row 23 values degrees links thresholds widths evidence (4*44+j) else true)=true
  rcases cases with rfl|rfl|rfl|rfl
  · rw [show 4*44+0=176 by rfl,ite_eq_left (by decide : 176<182)]
    exact row_176
  · rw [show 4*44+1=177 by rfl,ite_eq_left (by decide : 177<182)]
    exact row_177
  · rw [show 4*44+2=178 by rfl,ite_eq_left (by decide : 178<182)]
    exact row_178
  · rw [show 4*44+3=179 by rfl,ite_eq_left (by decide : 179<182)]
    exact row_179

end Erdos556External.TeamC46Data
