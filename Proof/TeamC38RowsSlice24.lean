module
import all TeamC38Tables

namespace Erdos556External.TeamC38Data

open TeamC38Rows TeamC38Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_96 : row 19 values degrees links thresholds widths evidence 96=true := by decide +kernel
private theorem row_97 : row 19 values degrees links thresholds widths evidence 97=true := by decide +kernel
private theorem row_98 : row 19 values degrees links thresholds widths evidence 98=true := by decide +kernel
private theorem row_99 : row 19 values degrees links thresholds widths evidence 99=true := by decide +kernel

theorem slice_24 : FiniteBooleanRows.slice 150 4 (row 19 values degrees links thresholds widths evidence) 24=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  change (if 4*24+j<150 then row 19 values degrees links thresholds widths evidence (4*24+j) else true)=true
  rcases cases with rfl|rfl|rfl|rfl
  · rw [show 4*24+0=96 by rfl,ite_eq_left (by decide : 96<150)]
    exact row_96
  · rw [show 4*24+1=97 by rfl,ite_eq_left (by decide : 97<150)]
    exact row_97
  · rw [show 4*24+2=98 by rfl,ite_eq_left (by decide : 98<150)]
    exact row_98
  · rw [show 4*24+3=99 by rfl,ite_eq_left (by decide : 99<150)]
    exact row_99

end Erdos556External.TeamC38Data
