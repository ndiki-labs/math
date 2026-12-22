module
import all TeamC40Tables

namespace Erdos556External.TeamC40Data

open TeamC40Rows TeamC40Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_152 : row 20 values degrees links thresholds widths evidence 152=true := by decide +kernel
private theorem row_153 : row 20 values degrees links thresholds widths evidence 153=true := by decide +kernel
private theorem row_154 : row 20 values degrees links thresholds widths evidence 154=true := by decide +kernel
private theorem row_155 : row 20 values degrees links thresholds widths evidence 155=true := by decide +kernel

theorem slice_38 : FiniteBooleanRows.slice 158 4 (row 20 values degrees links thresholds widths evidence) 38=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  change (if 4*38+j<158 then row 20 values degrees links thresholds widths evidence (4*38+j) else true)=true
  rcases cases with rfl|rfl|rfl|rfl
  · rw [show 4*38+0=152 by rfl,ite_eq_left (by decide : 152<158)]
    exact row_152
  · rw [show 4*38+1=153 by rfl,ite_eq_left (by decide : 153<158)]
    exact row_153
  · rw [show 4*38+2=154 by rfl,ite_eq_left (by decide : 154<158)]
    exact row_154
  · rw [show 4*38+3=155 by rfl,ite_eq_left (by decide : 155<158)]
    exact row_155

end Erdos556External.TeamC40Data
