module
import all TeamC56Tables

namespace Erdos556External.TeamC56Data

open TeamC56Rows TeamC56Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_124 : row 28 values degrees links thresholds widths evidence 124=true := by decide +kernel
private theorem row_125 : row 28 values degrees links thresholds widths evidence 125=true := by decide +kernel
private theorem row_126 : row 28 values degrees links thresholds widths evidence 126=true := by decide +kernel
private theorem row_127 : row 28 values degrees links thresholds widths evidence 127=true := by decide +kernel

theorem slice_31 : FiniteBooleanRows.slice 222 4 (row 28 values degrees links thresholds widths evidence) 31=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact row_124
  · exact row_125
  · exact row_126
  · exact row_127

end Erdos556External.TeamC56Data
