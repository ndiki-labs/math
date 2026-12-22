module
import all TeamC62Tables

namespace Erdos556External.TeamC62Data

open TeamC62Rows TeamC62Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_240 : row 31 values degrees links thresholds widths evidence 240=true := by decide +kernel
private theorem row_241 : row 31 values degrees links thresholds widths evidence 241=true := by decide +kernel
private theorem row_242 : row 31 values degrees links thresholds widths evidence 242=true := by decide +kernel
private theorem row_243 : row 31 values degrees links thresholds widths evidence 243=true := by decide +kernel

theorem slice_60 : FiniteBooleanRows.slice 246 4 (row 31 values degrees links thresholds widths evidence) 60=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact row_240
  · exact row_241
  · exact row_242
  · exact row_243

end Erdos556External.TeamC62Data
