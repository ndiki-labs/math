module
import all TeamC50Tables

namespace Erdos556External.TeamC50Data

open TeamC50Rows TeamC50Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_172 : row 25 values degrees links thresholds widths evidence 172=true := by decide +kernel
private theorem row_173 : row 25 values degrees links thresholds widths evidence 173=true := by decide +kernel
private theorem row_174 : row 25 values degrees links thresholds widths evidence 174=true := by decide +kernel
private theorem row_175 : row 25 values degrees links thresholds widths evidence 175=true := by decide +kernel

theorem slice_43 : FiniteBooleanRows.slice 198 4 (row 25 values degrees links thresholds widths evidence) 43=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact row_172
  · exact row_173
  · exact row_174
  · exact row_175

end Erdos556External.TeamC50Data
