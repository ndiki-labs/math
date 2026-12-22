module
import all TeamC62Tables

namespace Erdos556External.TeamC62Data

open TeamC62Rows TeamC62Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_236 : row 31 values degrees links thresholds widths evidence 236=true := by decide +kernel
private theorem row_237 : row 31 values degrees links thresholds widths evidence 237=true := by decide +kernel
private theorem row_238 : row 31 values degrees links thresholds widths evidence 238=true := by decide +kernel
private theorem row_239 : row 31 values degrees links thresholds widths evidence 239=true := by decide +kernel

theorem slice_59 : FiniteBooleanRows.slice 246 4 (row 31 values degrees links thresholds widths evidence) 59=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact row_236
  · exact row_237
  · exact row_238
  · exact row_239

end Erdos556External.TeamC62Data
