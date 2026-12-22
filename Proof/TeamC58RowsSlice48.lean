module
import all TeamC58Tables

namespace Erdos556External.TeamC58Data

open TeamC58Rows TeamC58Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_192 : row 29 values degrees links thresholds widths evidence 192=true := by decide +kernel
private theorem row_193 : row 29 values degrees links thresholds widths evidence 193=true := by decide +kernel
private theorem row_194 : row 29 values degrees links thresholds widths evidence 194=true := by decide +kernel
private theorem row_195 : row 29 values degrees links thresholds widths evidence 195=true := by decide +kernel

theorem slice_48 : FiniteBooleanRows.slice 230 4 (row 29 values degrees links thresholds widths evidence) 48=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact row_192
  · exact row_193
  · exact row_194
  · exact row_195

end Erdos556External.TeamC58Data
