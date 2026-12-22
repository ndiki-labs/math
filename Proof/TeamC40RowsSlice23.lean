module
import all TeamC40Tables

namespace Erdos556External.TeamC40Data

open TeamC40Rows TeamC40Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_92 : row 20 values degrees links thresholds widths evidence 92=true := by decide +kernel
private theorem row_93 : row 20 values degrees links thresholds widths evidence 93=true := by decide +kernel
private theorem row_94 : row 20 values degrees links thresholds widths evidence 94=true := by decide +kernel
private theorem row_95 : row 20 values degrees links thresholds widths evidence 95=true := by decide +kernel

theorem slice_23 : FiniteBooleanRows.slice 158 4 (row 20 values degrees links thresholds widths evidence) 23=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  change (if 4*23+j<158 then row 20 values degrees links thresholds widths evidence (4*23+j) else true)=true
  rcases cases with rfl|rfl|rfl|rfl
  · rw [show 4*23+0=92 by rfl,ite_eq_left (by decide : 92<158)]
    exact row_92
  · rw [show 4*23+1=93 by rfl,ite_eq_left (by decide : 93<158)]
    exact row_93
  · rw [show 4*23+2=94 by rfl,ite_eq_left (by decide : 94<158)]
    exact row_94
  · rw [show 4*23+3=95 by rfl,ite_eq_left (by decide : 95<158)]
    exact row_95

end Erdos556External.TeamC40Data
