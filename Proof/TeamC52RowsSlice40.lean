module
import all TeamC52Tables

namespace Erdos556External.TeamC52Data

open TeamC52Rows TeamC52Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_160 : row 26 values degrees links thresholds widths evidence 160=true := by decide +kernel
private theorem row_161 : row 26 values degrees links thresholds widths evidence 161=true := by decide +kernel
private theorem row_162 : row 26 values degrees links thresholds widths evidence 162=true := by decide +kernel
private theorem row_163 : row 26 values degrees links thresholds widths evidence 163=true := by decide +kernel

theorem slice_40 : FiniteBooleanRows.slice 206 4 (row 26 values degrees links thresholds widths evidence) 40=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact row_160
  · exact row_161
  · exact row_162
  · exact row_163

end Erdos556External.TeamC52Data
