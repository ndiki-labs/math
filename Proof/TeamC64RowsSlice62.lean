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

private theorem row_248 : row 32 values degrees links thresholds widths evidence 248=true := by decide +kernel
private theorem row_249 : row 32 values degrees links thresholds widths evidence 249=true := by decide +kernel
private theorem row_250 : row 32 values degrees links thresholds widths evidence 250=true := by decide +kernel
private theorem row_251 : row 32 values degrees links thresholds widths evidence 251=true := by decide +kernel

theorem slice_62 :
    FiniteBooleanRows.slice 254 4 (row 32 values degrees links thresholds widths evidence) 62=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact row_248
  · exact row_249
  · exact row_250
  · exact row_251

end Erdos556External.TeamC64Data
