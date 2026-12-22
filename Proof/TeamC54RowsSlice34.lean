module
import all TeamC54Tables

namespace Erdos556External.TeamC54Data

open TeamC54Rows TeamC54Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_136 : row 27 values degrees links thresholds widths evidence 136=true := by decide +kernel
private theorem row_137 : row 27 values degrees links thresholds widths evidence 137=true := by decide +kernel
private theorem row_138 : row 27 values degrees links thresholds widths evidence 138=true := by decide +kernel
private theorem row_139 : row 27 values degrees links thresholds widths evidence 139=true := by decide +kernel

theorem slice_34 : FiniteBooleanRows.slice 214 4 (row 27 values degrees links thresholds widths evidence) 34=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact row_136
  · exact row_137
  · exact row_138
  · exact row_139

end Erdos556External.TeamC54Data
