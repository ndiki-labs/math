module
import all TeamC34Tables

namespace Erdos556External.TeamC34Data

open TeamC34Rows TeamC34Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_116 : row 17 values degrees links thresholds widths evidence 116=true := by decide +kernel
private theorem row_117 : row 17 values degrees links thresholds widths evidence 117=true := by decide +kernel
private theorem row_118 : row 17 values degrees links thresholds widths evidence 118=true := by decide +kernel
private theorem row_119 : row 17 values degrees links thresholds widths evidence 119=true := by decide +kernel

theorem slice_29 : FiniteBooleanRows.slice 134 4 (row 17 values degrees links thresholds widths evidence) 29=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  change (if 4*29+j<134 then row 17 values degrees links thresholds widths evidence (4*29+j) else true)=true
  rcases cases with rfl|rfl|rfl|rfl
  · rw [show 4*29+0=116 by rfl,ite_eq_left (by decide : 116<134)]
    exact row_116
  · rw [show 4*29+1=117 by rfl,ite_eq_left (by decide : 117<134)]
    exact row_117
  · rw [show 4*29+2=118 by rfl,ite_eq_left (by decide : 118<134)]
    exact row_118
  · rw [show 4*29+3=119 by rfl,ite_eq_left (by decide : 119<134)]
    exact row_119

end Erdos556External.TeamC34Data
