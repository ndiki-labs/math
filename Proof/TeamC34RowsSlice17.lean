module
import all TeamC34Tables

namespace Erdos556External.TeamC34Data

open TeamC34Rows TeamC34Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_68 : row 17 values degrees links thresholds widths evidence 68=true := by decide +kernel
private theorem row_69 : row 17 values degrees links thresholds widths evidence 69=true := by decide +kernel
private theorem row_70 : row 17 values degrees links thresholds widths evidence 70=true := by decide +kernel
private theorem row_71 : row 17 values degrees links thresholds widths evidence 71=true := by decide +kernel

theorem slice_17 : FiniteBooleanRows.slice 134 4 (row 17 values degrees links thresholds widths evidence) 17=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  change (if 4*17+j<134 then row 17 values degrees links thresholds widths evidence (4*17+j) else true)=true
  rcases cases with rfl|rfl|rfl|rfl
  · rw [show 4*17+0=68 by rfl,ite_eq_left (by decide : 68<134)]
    exact row_68
  · rw [show 4*17+1=69 by rfl,ite_eq_left (by decide : 69<134)]
    exact row_69
  · rw [show 4*17+2=70 by rfl,ite_eq_left (by decide : 70<134)]
    exact row_70
  · rw [show 4*17+3=71 by rfl,ite_eq_left (by decide : 71<134)]
    exact row_71

end Erdos556External.TeamC34Data
