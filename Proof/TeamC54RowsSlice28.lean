module
import all TeamC54Tables

namespace Erdos556External.TeamC54Data

open TeamC54Rows TeamC54Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_112 : row 27 values degrees links thresholds widths evidence 112=true := by decide +kernel
private theorem row_113 : row 27 values degrees links thresholds widths evidence 113=true := by decide +kernel
private theorem row_114 : row 27 values degrees links thresholds widths evidence 114=true := by decide +kernel
private theorem row_115 : row 27 values degrees links thresholds widths evidence 115=true := by decide +kernel

theorem slice_28 : FiniteBooleanRows.slice 214 4 (row 27 values degrees links thresholds widths evidence) 28=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact row_112
  · exact row_113
  · exact row_114
  · exact row_115

end Erdos556External.TeamC54Data
