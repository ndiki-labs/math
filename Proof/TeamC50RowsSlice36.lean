module
import all TeamC50Tables

namespace Erdos556External.TeamC50Data

open TeamC50Rows TeamC50Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_144 : row 25 values degrees links thresholds widths evidence 144=true := by decide +kernel
private theorem row_145 : row 25 values degrees links thresholds widths evidence 145=true := by decide +kernel
private theorem row_146 : row 25 values degrees links thresholds widths evidence 146=true := by decide +kernel
private theorem row_147 : row 25 values degrees links thresholds widths evidence 147=true := by decide +kernel

theorem slice_36 : FiniteBooleanRows.slice 198 4 (row 25 values degrees links thresholds widths evidence) 36=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact row_144
  · exact row_145
  · exact row_146
  · exact row_147

end Erdos556External.TeamC50Data
