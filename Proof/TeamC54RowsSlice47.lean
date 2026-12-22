module
import all TeamC54Tables

namespace Erdos556External.TeamC54Data

open TeamC54Rows TeamC54Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_188 : row 27 values degrees links thresholds widths evidence 188=true := by decide +kernel
private theorem row_189 : row 27 values degrees links thresholds widths evidence 189=true := by decide +kernel
private theorem row_190 : row 27 values degrees links thresholds widths evidence 190=true := by decide +kernel
private theorem row_191 : row 27 values degrees links thresholds widths evidence 191=true := by decide +kernel

theorem slice_47 : FiniteBooleanRows.slice 214 4 (row 27 values degrees links thresholds widths evidence) 47=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact row_188
  · exact row_189
  · exact row_190
  · exact row_191

end Erdos556External.TeamC54Data
