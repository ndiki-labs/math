module
import all TeamC60RowsSmall
import all TeamC60RowsSlice30
import all TeamC60RowsSlice31
import all TeamC60RowsSlice32
import all TeamC60RowsSlice33
import all TeamC60RowsSlice34
import all TeamC60RowsSlice35
import all TeamC60RowsSlice36
import all TeamC60RowsSlice37
import all TeamC60RowsSlice38
import all TeamC60RowsSlice39
import all TeamC60RowsSlice40
import all TeamC60RowsSlice41
import all TeamC60RowsSlice42
import all TeamC60RowsSlice43
import all TeamC60RowsSlice44
import all TeamC60RowsSlice45
import all TeamC60RowsSlice46
import all TeamC60RowsSlice47
import all TeamC60RowsSlice48
import all TeamC60RowsSlice49
import all TeamC60RowsSlice50
import all TeamC60RowsSlice51
import all TeamC60RowsSlice52
import all TeamC60RowsSlice53
import all TeamC60RowsSlice54
import all TeamC60RowsSlice55
import all TeamC60RowsSlice56
import all TeamC60RowsSlice57
import all TeamC60RowsSlice58
import all TeamC60RowsSlice59
import all TeamC60Tables

namespace Erdos556External.TeamC60Data

open TeamC60Rows TeamC60Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem rows : (List.range (order 30+1)).all (row 30 values degrees links thresholds widths evidence)=true := by
  apply FiniteBooleanRows.of_slices (width := 4) (by decide)
  intro i within
  change i<60 at within
  have alternatives :
    i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨
    i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨
    i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨
    i=24 ∨ i=25 ∨ i=26 ∨ i=27 ∨ i=28 ∨ i=29 ∨ i=30 ∨ i=31 ∨
    i=32 ∨ i=33 ∨ i=34 ∨ i=35 ∨ i=36 ∨ i=37 ∨ i=38 ∨ i=39 ∨
    i=40 ∨ i=41 ∨ i=42 ∨ i=43 ∨ i=44 ∨ i=45 ∨ i=46 ∨ i=47 ∨
    i=48 ∨ i=49 ∨ i=50 ∨ i=51 ∨ i=52 ∨ i=53 ∨ i=54 ∨ i=55 ∨
    i=56 ∨ i=57 ∨ i=58 ∨ i=59 := by omega
  rcases alternatives with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

theorem profile : Nonempty (Schedule 30) :=
  from_rows 30 rfl values degrees links thresholds widths evidence rows (by decide)

#print axioms profile
end Erdos556External.TeamC60Data
