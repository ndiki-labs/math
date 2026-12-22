module
import all TeamC64Tables
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private adaptive profile for the half-length 32. -/
namespace Erdos556External.TeamC64Data

open Erdos556External.Even47Numerics (order pairs)
open Erdos556External.TeamC64Rows
open Erdos556External.EvenAdaptiveDetourNumbers (detour)
open Erdos556External.EvenDepartureSpan (Enough)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

open Erdos556External.TeamC64Tables

private theorem row_244 : row 32 values degrees links thresholds widths evidence 244=true := by decide +kernel
private theorem row_245 : row 32 values degrees links thresholds widths evidence 245=true := by decide +kernel
private theorem row_246 : row 32 values degrees links thresholds widths evidence 246=true := by decide +kernel
private theorem row_247 : row 32 values degrees links thresholds widths evidence 247=true := by decide +kernel

theorem slice_61 :
    FiniteBooleanRows.slice 254 4 (row 32 values degrees links thresholds widths evidence) 61=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact row_244
  · exact row_245
  · exact row_246
  · exact row_247

end Erdos556External.TeamC64Data
