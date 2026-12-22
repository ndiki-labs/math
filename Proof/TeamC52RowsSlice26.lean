module
import all TeamC52Tables

namespace Erdos556External.TeamC52Data

open TeamC52Rows TeamC52Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_104 : row 26 values degrees links thresholds widths evidence 104=true := by decide +kernel
private theorem row_105 : row 26 values degrees links thresholds widths evidence 105=true := by decide +kernel
private theorem row_106 : row 26 values degrees links thresholds widths evidence 106=true := by decide +kernel
private theorem row_107 : row 26 values degrees links thresholds widths evidence 107=true := by decide +kernel

theorem slice_26 : FiniteBooleanRows.slice 206 4 (row 26 values degrees links thresholds widths evidence) 26=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact row_104
  · exact row_105
  · exact row_106
  · exact row_107

end Erdos556External.TeamC52Data
