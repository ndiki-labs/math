module
import all TeamC70Tables
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private adaptive profile for the half-length 35. -/
namespace Erdos556External.TeamC70Data

open Erdos556External.Even47Numerics (order pairs)
open Erdos556External.TeamC70Rows
open Erdos556External.EvenAdaptiveDetourNumbers (detour)
open Erdos556External.EvenDepartureSpan (Enough)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

open Erdos556External.TeamC70Tables

theorem slice_14 :
    FiniteBooleanRows.slice 278 8 (row 35 values degrees links thresholds widths evidence) 14=true := by decide +kernel

theorem slice_15 :
    FiniteBooleanRows.slice 278 8 (row 35 values degrees links thresholds widths evidence) 15=true := by decide +kernel

theorem slice_16 :
    FiniteBooleanRows.slice 278 8 (row 35 values degrees links thresholds widths evidence) 16=true := by decide +kernel

theorem slice_17 :
    FiniteBooleanRows.slice 278 8 (row 35 values degrees links thresholds widths evidence) 17=true := by decide +kernel

theorem slice_18 :
    FiniteBooleanRows.slice 278 8 (row 35 values degrees links thresholds widths evidence) 18=true := by decide +kernel

theorem slice_19 :
    FiniteBooleanRows.slice 278 8 (row 35 values degrees links thresholds widths evidence) 19=true := by decide +kernel

theorem slice_20 :
    FiniteBooleanRows.slice 278 8 (row 35 values degrees links thresholds widths evidence) 20=true := by decide +kernel

end Erdos556External.TeamC70Data
