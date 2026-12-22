module
import all TeamC52Tables

namespace Erdos556External.TeamC52Data

open TeamC52Rows TeamC52Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_168 : row 26 values degrees links thresholds widths evidence 168=true := by decide +kernel
private theorem row_169 : row 26 values degrees links thresholds widths evidence 169=true := by decide +kernel
private theorem row_170 : row 26 values degrees links thresholds widths evidence 170=true := by decide +kernel
private theorem row_171 : row 26 values degrees links thresholds widths evidence 171=true := by decide +kernel

theorem slice_42 : FiniteBooleanRows.slice 206 4 (row 26 values degrees links thresholds widths evidence) 42=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact row_168
  · exact row_169
  · exact row_170
  · exact row_171

end Erdos556External.TeamC52Data
