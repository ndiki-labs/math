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

theorem slice_7 :
    FiniteBooleanRows.slice 278 8 (row 35 values degrees links thresholds widths evidence) 7=true := by decide +kernel

theorem slice_8 :
    FiniteBooleanRows.slice 278 8 (row 35 values degrees links thresholds widths evidence) 8=true := by decide +kernel

theorem slice_9 :
    FiniteBooleanRows.slice 278 8 (row 35 values degrees links thresholds widths evidence) 9=true := by decide +kernel

theorem slice_10 :
    FiniteBooleanRows.slice 278 8 (row 35 values degrees links thresholds widths evidence) 10=true := by decide +kernel

theorem slice_11 :
    FiniteBooleanRows.slice 278 8 (row 35 values degrees links thresholds widths evidence) 11=true := by decide +kernel

theorem slice_12 :
    FiniteBooleanRows.slice 278 8 (row 35 values degrees links thresholds widths evidence) 12=true := by decide +kernel

theorem slice_13 :
    FiniteBooleanRows.slice 278 8 (row 35 values degrees links thresholds widths evidence) 13=true := by decide +kernel

end Erdos556External.TeamC70Data
