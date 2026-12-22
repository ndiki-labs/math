module
import all TeamC66RowsSmall
import all TeamC66RowsSlice33
import all TeamC66RowsSlice34
import all TeamC66RowsSlice35
import all TeamC66RowsSlice36
import all TeamC66RowsSlice37
import all TeamC66RowsSlice38
import all TeamC66RowsSlice39
import all TeamC66RowsSlice40
import all TeamC66RowsSlice41
import all TeamC66RowsSlice42
import all TeamC66RowsSlice43
import all TeamC66RowsSlice44
import all TeamC66RowsSlice45
import all TeamC66RowsSlice46
import all TeamC66RowsSlice47
import all TeamC66RowsSlice48
import all TeamC66RowsSlice49
import all TeamC66RowsSlice50
import all TeamC66RowsSlice51
import all TeamC66RowsSlice52
import all TeamC66RowsSlice53
import all TeamC66RowsSlice54
import all TeamC66RowsSlice55
import all TeamC66RowsSlice56
import all TeamC66RowsSlice57
import all TeamC66RowsSlice58
import all TeamC66RowsSlice59
import all TeamC66RowsSlice60
import all TeamC66RowsSlice61
import all TeamC66RowsSlice62
import all TeamC66RowsSlice63
import all TeamC66RowsSlice64
import all TeamC66RowsSlice65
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

private theorem rows : (List.range (order 33+1)).all (row 33 values degrees links thresholds widths evidence)=true := by
  apply FiniteBooleanRows.of_slices (width := 4) (by decide)
  intro i within
  change i<66 at within
  have alternatives : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14
    ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨ i=24 ∨ i=25 ∨ i=26 ∨ i=27 ∨
    i=28 ∨ i=29 ∨ i=30 ∨ i=31 ∨ i=32 ∨ i=33 ∨ i=34 ∨ i=35 ∨ i=36 ∨ i=37 ∨ i=38 ∨ i=39 ∨ i=40 ∨
    i=41 ∨ i=42 ∨ i=43 ∨ i=44 ∨ i=45 ∨ i=46 ∨ i=47 ∨ i=48 ∨ i=49 ∨ i=50 ∨ i=51 ∨ i=52 ∨ i=53 ∨
    i=54 ∨ i=55 ∨ i=56 ∨ i=57 ∨ i=58 ∨ i=59 ∨ i=60 ∨ i=61 ∨ i=62 ∨ i=63 ∨ i=64 ∨ i=65 := by omega
  rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact slice_34
  · exact slice_35
  · exact slice_36
  · exact slice_37
  · exact slice_38
  · exact slice_39
  · exact slice_40
  · exact slice_41
  · exact slice_42
  · exact slice_43
  · exact slice_44
  · exact slice_45
  · exact slice_46
  · exact slice_47
  · exact slice_48
  · exact slice_49
  · exact slice_50
  · exact slice_51
  · exact slice_52
  · exact slice_53
  · exact slice_54
  · exact slice_55
  · exact slice_56
  · exact slice_57
  · exact slice_58
  · exact slice_59
  · exact slice_60
  · exact slice_61
  · exact slice_62
  · exact slice_63
  · exact slice_64
  · exact slice_65

theorem profile : Nonempty (Schedule 33) :=
  from_rows 33 rfl values degrees links thresholds widths evidence rows (by decide +kernel)

#print axioms profile

end Erdos556External.TeamC66Data
