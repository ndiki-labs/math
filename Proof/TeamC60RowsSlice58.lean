module
import all TeamC60Tables

namespace Erdos556External.TeamC60Data

open TeamC60Rows TeamC60Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_232 : row 30 values degrees links thresholds widths evidence 232=true := by decide +kernel
private theorem row_233 : row 30 values degrees links thresholds widths evidence 233=true := by decide +kernel
private theorem row_234 : row 30 values degrees links thresholds widths evidence 234=true := by decide +kernel
private theorem row_235 : row 30 values degrees links thresholds widths evidence 235=true := by decide +kernel

theorem slice_58 : FiniteBooleanRows.slice 238 4 (row 30 values degrees links thresholds widths evidence) 58=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact row_232
  · exact row_233
  · exact row_234
  · exact row_235

end Erdos556External.TeamC60Data
