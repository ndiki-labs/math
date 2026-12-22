module
import all TeamC56Tables

namespace Erdos556External.TeamC56Data

open TeamC56Rows TeamC56Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_204 : row 28 values degrees links thresholds widths evidence 204=true := by decide +kernel
private theorem row_205 : row 28 values degrees links thresholds widths evidence 205=true := by decide +kernel
private theorem row_206 : row 28 values degrees links thresholds widths evidence 206=true := by decide +kernel
private theorem row_207 : row 28 values degrees links thresholds widths evidence 207=true := by decide +kernel

theorem slice_51 : FiniteBooleanRows.slice 222 4 (row 28 values degrees links thresholds widths evidence) 51=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact row_204
  · exact row_205
  · exact row_206
  · exact row_207

end Erdos556External.TeamC56Data
