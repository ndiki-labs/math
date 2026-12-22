module
import all TeamC62Tables

namespace Erdos556External.TeamC62Data

open TeamC62Rows TeamC62Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_224 : row 31 values degrees links thresholds widths evidence 224=true := by decide +kernel
private theorem row_225 : row 31 values degrees links thresholds widths evidence 225=true := by decide +kernel
private theorem row_226 : row 31 values degrees links thresholds widths evidence 226=true := by decide +kernel
private theorem row_227 : row 31 values degrees links thresholds widths evidence 227=true := by decide +kernel

theorem slice_56 : FiniteBooleanRows.slice 246 4 (row 31 values degrees links thresholds widths evidence) 56=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact row_224
  · exact row_225
  · exact row_226
  · exact row_227

end Erdos556External.TeamC62Data
