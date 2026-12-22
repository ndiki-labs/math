module
import all TeamC54Tables

namespace Erdos556External.TeamC54Data

open TeamC54Rows TeamC54Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_152 : row 27 values degrees links thresholds widths evidence 152=true := by decide +kernel
private theorem row_153 : row 27 values degrees links thresholds widths evidence 153=true := by decide +kernel
private theorem row_154 : row 27 values degrees links thresholds widths evidence 154=true := by decide +kernel
private theorem row_155 : row 27 values degrees links thresholds widths evidence 155=true := by decide +kernel

theorem slice_38 : FiniteBooleanRows.slice 214 4 (row 27 values degrees links thresholds widths evidence) 38=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact row_152
  · exact row_153
  · exact row_154
  · exact row_155

end Erdos556External.TeamC54Data
