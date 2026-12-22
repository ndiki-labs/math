module
import all TeamC48Tables

namespace Erdos556External.TeamC48Data

open TeamC48Rows TeamC48Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_100 : row 24 values degrees links thresholds widths evidence 100=true := by decide +kernel
private theorem row_101 : row 24 values degrees links thresholds widths evidence 101=true := by decide +kernel
private theorem row_102 : row 24 values degrees links thresholds widths evidence 102=true := by decide +kernel
private theorem row_103 : row 24 values degrees links thresholds widths evidence 103=true := by decide +kernel

theorem slice_25 : FiniteBooleanRows.slice 190 4 (row 24 values degrees links thresholds widths evidence) 25=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact row_100
  · exact row_101
  · exact row_102
  · exact row_103

end Erdos556External.TeamC48Data
