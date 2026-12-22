module
import all TeamC48Tables

namespace Erdos556External.TeamC48Data

open TeamC48Rows TeamC48Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_188 : row 24 values degrees links thresholds widths evidence 188=true := by decide +kernel
private theorem row_189 : row 24 values degrees links thresholds widths evidence 189=true := by decide +kernel

theorem slice_47 : FiniteBooleanRows.slice 190 4 (row 24 values degrees links thresholds widths evidence) 47=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact row_188
  · exact row_189
  · rfl
  · rfl

end Erdos556External.TeamC48Data
