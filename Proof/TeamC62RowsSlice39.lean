module
import all TeamC62Tables

namespace Erdos556External.TeamC62Data

open TeamC62Rows TeamC62Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_156 : row 31 values degrees links thresholds widths evidence 156=true := by decide +kernel
private theorem row_157 : row 31 values degrees links thresholds widths evidence 157=true := by decide +kernel
private theorem row_158 : row 31 values degrees links thresholds widths evidence 158=true := by decide +kernel
private theorem row_159 : row 31 values degrees links thresholds widths evidence 159=true := by decide +kernel

theorem slice_39 : FiniteBooleanRows.slice 246 4 (row 31 values degrees links thresholds widths evidence) 39=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact row_156
  · exact row_157
  · exact row_158
  · exact row_159

end Erdos556External.TeamC62Data
