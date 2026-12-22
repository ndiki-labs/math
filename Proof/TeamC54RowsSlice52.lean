module
import all TeamC54Tables

namespace Erdos556External.TeamC54Data

open TeamC54Rows TeamC54Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_208 : row 27 values degrees links thresholds widths evidence 208=true := by decide +kernel
private theorem row_209 : row 27 values degrees links thresholds widths evidence 209=true := by decide +kernel
private theorem row_210 : row 27 values degrees links thresholds widths evidence 210=true := by decide +kernel
private theorem row_211 : row 27 values degrees links thresholds widths evidence 211=true := by decide +kernel

theorem slice_52 : FiniteBooleanRows.slice 214 4 (row 27 values degrees links thresholds widths evidence) 52=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact row_208
  · exact row_209
  · exact row_210
  · exact row_211

end Erdos556External.TeamC54Data
