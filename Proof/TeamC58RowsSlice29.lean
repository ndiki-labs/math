module
import all TeamC58Tables

namespace Erdos556External.TeamC58Data

open TeamC58Rows TeamC58Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_116 : row 29 values degrees links thresholds widths evidence 116=true := by decide +kernel
private theorem row_117 : row 29 values degrees links thresholds widths evidence 117=true := by decide +kernel
private theorem row_118 : row 29 values degrees links thresholds widths evidence 118=true := by decide +kernel
private theorem row_119 : row 29 values degrees links thresholds widths evidence 119=true := by decide +kernel

theorem slice_29 : FiniteBooleanRows.slice 230 4 (row 29 values degrees links thresholds widths evidence) 29=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact row_116
  · exact row_117
  · exact row_118
  · exact row_119

end Erdos556External.TeamC58Data
