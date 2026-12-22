module
import all TeamC60Tables

namespace Erdos556External.TeamC60Data

open TeamC60Rows TeamC60Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_132 : row 30 values degrees links thresholds widths evidence 132=true := by decide +kernel
private theorem row_133 : row 30 values degrees links thresholds widths evidence 133=true := by decide +kernel
private theorem row_134 : row 30 values degrees links thresholds widths evidence 134=true := by decide +kernel
private theorem row_135 : row 30 values degrees links thresholds widths evidence 135=true := by decide +kernel

theorem slice_33 : FiniteBooleanRows.slice 238 4 (row 30 values degrees links thresholds widths evidence) 33=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact row_132
  · exact row_133
  · exact row_134
  · exact row_135

end Erdos556External.TeamC60Data
