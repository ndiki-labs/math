module
import all TeamC52Tables

namespace Erdos556External.TeamC52Data

open TeamC52Rows TeamC52Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_180 : row 26 values degrees links thresholds widths evidence 180=true := by decide +kernel
private theorem row_181 : row 26 values degrees links thresholds widths evidence 181=true := by decide +kernel
private theorem row_182 : row 26 values degrees links thresholds widths evidence 182=true := by decide +kernel
private theorem row_183 : row 26 values degrees links thresholds widths evidence 183=true := by decide +kernel

theorem slice_45 : FiniteBooleanRows.slice 206 4 (row 26 values degrees links thresholds widths evidence) 45=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact row_180
  · exact row_181
  · exact row_182
  · exact row_183

end Erdos556External.TeamC52Data
