module
import all TeamC48Tables

namespace Erdos556External.TeamC48Data

open TeamC48Rows TeamC48Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_96 : row 24 values degrees links thresholds widths evidence 96=true := by decide +kernel
private theorem row_97 : row 24 values degrees links thresholds widths evidence 97=true := by decide +kernel
private theorem row_98 : row 24 values degrees links thresholds widths evidence 98=true := by decide +kernel
private theorem row_99 : row 24 values degrees links thresholds widths evidence 99=true := by decide +kernel

theorem slice_24 : FiniteBooleanRows.slice 190 4 (row 24 values degrees links thresholds widths evidence) 24=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact row_96
  · exact row_97
  · exact row_98
  · exact row_99

end Erdos556External.TeamC48Data
