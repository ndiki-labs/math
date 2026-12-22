module
import all TeamC56Tables

namespace Erdos556External.TeamC56Data

open TeamC56Rows TeamC56Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_184 : row 28 values degrees links thresholds widths evidence 184=true := by decide +kernel
private theorem row_185 : row 28 values degrees links thresholds widths evidence 185=true := by decide +kernel
private theorem row_186 : row 28 values degrees links thresholds widths evidence 186=true := by decide +kernel
private theorem row_187 : row 28 values degrees links thresholds widths evidence 187=true := by decide +kernel

theorem slice_46 : FiniteBooleanRows.slice 222 4 (row 28 values degrees links thresholds widths evidence) 46=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact row_184
  · exact row_185
  · exact row_186
  · exact row_187

end Erdos556External.TeamC56Data
