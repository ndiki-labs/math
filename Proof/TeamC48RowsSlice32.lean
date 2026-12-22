module
import all TeamC48Tables

namespace Erdos556External.TeamC48Data

open TeamC48Rows TeamC48Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_128 : row 24 values degrees links thresholds widths evidence 128=true := by decide +kernel
private theorem row_129 : row 24 values degrees links thresholds widths evidence 129=true := by decide +kernel
private theorem row_130 : row 24 values degrees links thresholds widths evidence 130=true := by decide +kernel
private theorem row_131 : row 24 values degrees links thresholds widths evidence 131=true := by decide +kernel

theorem slice_32 : FiniteBooleanRows.slice 190 4 (row 24 values degrees links thresholds widths evidence) 32=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact row_128
  · exact row_129
  · exact row_130
  · exact row_131

end Erdos556External.TeamC48Data
