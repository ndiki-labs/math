module
import all TeamC62Tables

namespace Erdos556External.TeamC62Data

open TeamC62Rows TeamC62Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_212 : row 31 values degrees links thresholds widths evidence 212=true := by decide +kernel
private theorem row_213 : row 31 values degrees links thresholds widths evidence 213=true := by decide +kernel
private theorem row_214 : row 31 values degrees links thresholds widths evidence 214=true := by decide +kernel
private theorem row_215 : row 31 values degrees links thresholds widths evidence 215=true := by decide +kernel

theorem slice_53 : FiniteBooleanRows.slice 246 4 (row 31 values degrees links thresholds widths evidence) 53=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact row_212
  · exact row_213
  · exact row_214
  · exact row_215

end Erdos556External.TeamC62Data
