module
import all TeamC66Tables
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private adaptive profile for the half-length 33. -/
namespace Erdos556External.TeamC66Data

open Erdos556External.Even47Numerics (order pairs)
open Erdos556External.TeamC66Rows
open Erdos556External.EvenAdaptiveDetourNumbers (detour)
open Erdos556External.EvenDepartureSpan (Enough)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

open Erdos556External.TeamC66Tables

theorem slice_47 :
    FiniteBooleanRows.slice 262 4 (row 33 values degrees links thresholds widths evidence) 47=true := by decide +kernel

end Erdos556External.TeamC66Data
