module
import all TeamC46Tables

namespace Erdos556External.TeamC46Data

open TeamC46Rows TeamC46Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_104 : row 23 values degrees links thresholds widths evidence 104=true := by decide +kernel
private theorem row_105 : row 23 values degrees links thresholds widths evidence 105=true := by decide +kernel
private theorem row_106 : row 23 values degrees links thresholds widths evidence 106=true := by decide +kernel
private theorem row_107 : row 23 values degrees links thresholds widths evidence 107=true := by decide +kernel

theorem slice_26 : FiniteBooleanRows.slice 182 4 (row 23 values degrees links thresholds widths evidence) 26=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  change (if 4*26+j<182 then row 23 values degrees links thresholds widths evidence (4*26+j) else true)=true
  rcases cases with rfl|rfl|rfl|rfl
  · rw [show 4*26+0=104 by rfl,ite_eq_left (by decide : 104<182)]
    exact row_104
  · rw [show 4*26+1=105 by rfl,ite_eq_left (by decide : 105<182)]
    exact row_105
  · rw [show 4*26+2=106 by rfl,ite_eq_left (by decide : 106<182)]
    exact row_106
  · rw [show 4*26+3=107 by rfl,ite_eq_left (by decide : 107<182)]
    exact row_107

end Erdos556External.TeamC46Data
