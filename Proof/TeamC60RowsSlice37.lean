module
import all TeamC60Tables

namespace Erdos556External.TeamC60Data

open TeamC60Rows TeamC60Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_148 : row 30 values degrees links thresholds widths evidence 148=true := by decide +kernel
private theorem row_149 : row 30 values degrees links thresholds widths evidence 149=true := by decide +kernel
private theorem row_150 : row 30 values degrees links thresholds widths evidence 150=true := by decide +kernel
private theorem row_151 : row 30 values degrees links thresholds widths evidence 151=true := by decide +kernel

theorem slice_37 : FiniteBooleanRows.slice 238 4 (row 30 values degrees links thresholds widths evidence) 37=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact row_148
  · exact row_149
  · exact row_150
  · exact row_151

end Erdos556External.TeamC60Data
