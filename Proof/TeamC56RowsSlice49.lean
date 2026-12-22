module
import all TeamC56Tables

namespace Erdos556External.TeamC56Data

open TeamC56Rows TeamC56Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_196 : row 28 values degrees links thresholds widths evidence 196=true := by decide +kernel
private theorem row_197 : row 28 values degrees links thresholds widths evidence 197=true := by decide +kernel
private theorem row_198 : row 28 values degrees links thresholds widths evidence 198=true := by decide +kernel
private theorem row_199 : row 28 values degrees links thresholds widths evidence 199=true := by decide +kernel

theorem slice_49 : FiniteBooleanRows.slice 222 4 (row 28 values degrees links thresholds widths evidence) 49=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact row_196
  · exact row_197
  · exact row_198
  · exact row_199

end Erdos556External.TeamC56Data
