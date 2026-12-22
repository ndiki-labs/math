module
import all TeamC68RowsBand0
import all TeamC68RowsBand1
import all TeamC68RowsBand2
import all TeamC68RowsSlice21
import all TeamC68RowsSlice22
import all TeamC68RowsSlice23
import all TeamC68RowsSlice24
import all TeamC68RowsSlice25
import all TeamC68RowsSlice26
import all TeamC68RowsSlice27
import all TeamC68RowsSlice28
import all TeamC68RowsSlice29
import all TeamC68RowsSlice30
import all TeamC68RowsSlice31
import all TeamC68RowsSlice32
import all TeamC68RowsSlice33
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

private theorem rows : (List.range (order 34+1)).all (row 34 values degrees links thresholds widths evidence)=true := by
  apply FiniteBooleanRows.of_slices (width := 8) (by decide)
  intro i within
  change i<34 at within
  have alternatives : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14
    ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨ i=24 ∨ i=25 ∨ i=26 ∨ i=27 ∨
    i=28 ∨ i=29 ∨ i=30 ∨ i=31 ∨ i=32 ∨ i=33 := by omega
  rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
  · exact slice_0
  · exact slice_1
  · exact slice_2
  · exact slice_3
  · exact slice_4
  · exact slice_5
  · exact slice_6
  · exact slice_7
  · exact slice_8
  · exact slice_9
  · exact slice_10
  · exact slice_11
  · exact slice_12
  · exact slice_13
  · exact slice_14
  · exact slice_15
  · exact slice_16
  · exact slice_17
  · exact slice_18
  · exact slice_19
  · exact slice_20
  · exact slice_21
  · exact slice_22
  · exact slice_23
  · exact slice_24
  · exact slice_25
  · exact slice_26
  · exact slice_27
  · exact slice_28
  · exact slice_29
  · exact slice_30
  · exact slice_31
  · exact slice_32
  · exact slice_33

theorem profile : Nonempty (Schedule 34) :=
  from_rows 34 rfl values degrees links thresholds widths evidence rows (by decide +kernel)

#print axioms profile

end Erdos556External.TeamC68Data
