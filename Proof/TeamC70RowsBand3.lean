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

theorem slice_21 :
    FiniteBooleanRows.slice 278 8 (row 35 values degrees links thresholds widths evidence) 21=true := by decide +kernel

theorem slice_22 :
    FiniteBooleanRows.slice 278 8 (row 35 values degrees links thresholds widths evidence) 22=true := by decide +kernel

theorem slice_23 :
    FiniteBooleanRows.slice 278 8 (row 35 values degrees links thresholds widths evidence) 23=true := by decide +kernel

theorem slice_24 :
    FiniteBooleanRows.slice 278 8 (row 35 values degrees links thresholds widths evidence) 24=true := by decide +kernel

theorem slice_25 :
    FiniteBooleanRows.slice 278 8 (row 35 values degrees links thresholds widths evidence) 25=true := by decide +kernel

theorem slice_26 :
    FiniteBooleanRows.slice 278 8 (row 35 values degrees links thresholds widths evidence) 26=true := by decide +kernel

theorem slice_27 :
    FiniteBooleanRows.slice 278 8 (row 35 values degrees links thresholds widths evidence) 27=true := by decide +kernel

end Erdos556External.TeamC70Data
