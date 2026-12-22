module
import all TeamC62Tables

namespace Erdos556External.TeamC62Data

open TeamC62Rows TeamC62Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_216 : row 31 values degrees links thresholds widths evidence 216=true := by decide +kernel
private theorem row_217 : row 31 values degrees links thresholds widths evidence 217=true := by decide +kernel
private theorem row_218 : row 31 values degrees links thresholds widths evidence 218=true := by decide +kernel
private theorem row_219 : row 31 values degrees links thresholds widths evidence 219=true := by decide +kernel

theorem slice_54 : FiniteBooleanRows.slice 246 4 (row 31 values degrees links thresholds widths evidence) 54=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact row_216
  · exact row_217
  · exact row_218
  · exact row_219

end Erdos556External.TeamC62Data
