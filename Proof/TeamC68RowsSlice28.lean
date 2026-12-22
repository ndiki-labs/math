module
import all TeamC68RowsSplit
import all TeamC68RowsHalf56
import all TeamC68RowsHalf57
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

theorem slice_28 :
    FiniteBooleanRows.slice 270 8 (row 34 values degrees links thresholds widths evidence) 28=true := FiniteBooleanRows.join_four slice_half_56 slice_half_57

end Erdos556External.TeamC68Data
