module
import all TeamC50Tables

namespace Erdos556External.TeamC50Data

open TeamC50Rows TeamC50Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_176 : row 25 values degrees links thresholds widths evidence 176=true := by decide +kernel
private theorem row_177 : row 25 values degrees links thresholds widths evidence 177=true := by decide +kernel
private theorem row_178 : row 25 values degrees links thresholds widths evidence 178=true := by decide +kernel
private theorem row_179 : row 25 values degrees links thresholds widths evidence 179=true := by decide +kernel

theorem slice_44 : FiniteBooleanRows.slice 198 4 (row 25 values degrees links thresholds widths evidence) 44=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact row_176
  · exact row_177
  · exact row_178
  · exact row_179

end Erdos556External.TeamC50Data
