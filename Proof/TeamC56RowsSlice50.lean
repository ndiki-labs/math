module
import all TeamC56Tables

namespace Erdos556External.TeamC56Data

open TeamC56Rows TeamC56Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_200 : row 28 values degrees links thresholds widths evidence 200=true := by decide +kernel
private theorem row_201 : row 28 values degrees links thresholds widths evidence 201=true := by decide +kernel
private theorem row_202 : row 28 values degrees links thresholds widths evidence 202=true := by decide +kernel
private theorem row_203 : row 28 values degrees links thresholds widths evidence 203=true := by decide +kernel

theorem slice_50 : FiniteBooleanRows.slice 222 4 (row 28 values degrees links thresholds widths evidence) 50=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact row_200
  · exact row_201
  · exact row_202
  · exact row_203

end Erdos556External.TeamC56Data
