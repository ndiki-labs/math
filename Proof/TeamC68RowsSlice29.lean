module
import all TeamC68RowsSplit
import all TeamC68RowsHalf58
import all TeamC68RowsHalf59
import all TeamC68Tables
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private adaptive profile for the half-length 34. -/
namespace Erdos556External.TeamC68Data

open Erdos556External.Even47Numerics (order pairs)
open Erdos556External.TeamC68Rows
open Erdos556External.EvenAdaptiveDetourNumbers (detour)
open Erdos556External.EvenDepartureSpan (Enough)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

open Erdos556External.TeamC68Tables

theorem slice_29 :
    FiniteBooleanRows.slice 270 8 (row 34 values degrees links thresholds widths evidence) 29=true := FiniteBooleanRows.join_four slice_half_58 slice_half_59

end Erdos556External.TeamC68Data
