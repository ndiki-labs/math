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

theorem slice_28 :
    FiniteBooleanRows.slice 278 8 (row 35 values degrees links thresholds widths evidence) 28=true := by decide +kernel

theorem slice_29 :
    FiniteBooleanRows.slice 278 8 (row 35 values degrees links thresholds widths evidence) 29=true := by decide +kernel

theorem slice_30 :
    FiniteBooleanRows.slice 278 8 (row 35 values degrees links thresholds widths evidence) 30=true := by decide +kernel

theorem slice_31 :
    FiniteBooleanRows.slice 278 8 (row 35 values degrees links thresholds widths evidence) 31=true := by decide +kernel

theorem slice_32 :
    FiniteBooleanRows.slice 278 8 (row 35 values degrees links thresholds widths evidence) 32=true := by decide +kernel

theorem slice_33 :
    FiniteBooleanRows.slice 278 8 (row 35 values degrees links thresholds widths evidence) 33=true := by decide +kernel

theorem slice_34 :
    FiniteBooleanRows.slice 278 8 (row 35 values degrees links thresholds widths evidence) 34=true := by decide +kernel

end Erdos556External.TeamC70Data
