module
import all TeamC68RowsSplit
import all TeamC68RowsHalf64
import all TeamC68RowsHalf65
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

theorem slice_32 :
    FiniteBooleanRows.slice 270 8 (row 34 values degrees links thresholds widths evidence) 32=true := FiniteBooleanRows.join_four slice_half_64 slice_half_65

end Erdos556External.TeamC68Data
