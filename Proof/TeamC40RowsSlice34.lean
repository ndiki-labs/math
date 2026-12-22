module
import all TeamC40Tables

namespace Erdos556External.TeamC40Data

open TeamC40Rows TeamC40Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_136 : row 20 values degrees links thresholds widths evidence 136=true := by decide +kernel
private theorem row_137 : row 20 values degrees links thresholds widths evidence 137=true := by decide +kernel
private theorem row_138 : row 20 values degrees links thresholds widths evidence 138=true := by decide +kernel
private theorem row_139 : row 20 values degrees links thresholds widths evidence 139=true := by decide +kernel

theorem slice_34 : FiniteBooleanRows.slice 158 4 (row 20 values degrees links thresholds widths evidence) 34=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  change (if 4*34+j<158 then row 20 values degrees links thresholds widths evidence (4*34+j) else true)=true
  rcases cases with rfl|rfl|rfl|rfl
  · rw [show 4*34+0=136 by rfl,ite_eq_left (by decide : 136<158)]
    exact row_136
  · rw [show 4*34+1=137 by rfl,ite_eq_left (by decide : 137<158)]
    exact row_137
  · rw [show 4*34+2=138 by rfl,ite_eq_left (by decide : 138<158)]
    exact row_138
  · rw [show 4*34+3=139 by rfl,ite_eq_left (by decide : 139<158)]
    exact row_139

end Erdos556External.TeamC40Data
