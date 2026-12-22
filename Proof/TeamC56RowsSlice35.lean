module
import all TeamC56Tables

namespace Erdos556External.TeamC56Data

open TeamC56Rows TeamC56Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_140 : row 28 values degrees links thresholds widths evidence 140=true := by decide +kernel
private theorem row_141 : row 28 values degrees links thresholds widths evidence 141=true := by decide +kernel
private theorem row_142 : row 28 values degrees links thresholds widths evidence 142=true := by decide +kernel
private theorem row_143 : row 28 values degrees links thresholds widths evidence 143=true := by decide +kernel

theorem slice_35 : FiniteBooleanRows.slice 222 4 (row 28 values degrees links thresholds widths evidence) 35=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact row_140
  · exact row_141
  · exact row_142
  · exact row_143

end Erdos556External.TeamC56Data
