module
import all TeamC42RowsSmall
import all TeamC42RowsSlice21
import all TeamC42RowsSlice22
import all TeamC42RowsSlice23
import all TeamC42RowsSlice24
import all TeamC42RowsSlice25
import all TeamC42RowsSlice26
import all TeamC42RowsSlice27
import all TeamC42RowsSlice28
import all TeamC42RowsSlice29
import all TeamC42RowsSlice30
import all TeamC42RowsSlice31
import all TeamC42RowsSlice32
import all TeamC42RowsSlice33
import all TeamC42RowsSlice34
import all TeamC42RowsSlice35
import all TeamC42RowsSlice36
import all TeamC42RowsSlice37
import all TeamC42RowsSlice38
import all TeamC42RowsSlice39
import all TeamC42RowsSlice40
import all TeamC42RowsSlice41
import all TeamC42Tables

namespace Erdos556External.TeamC42Data

open TeamC42Rows TeamC42Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem rows : (List.range (order 21+1)).all (row 21 values degrees links thresholds widths evidence)=true := by
  apply FiniteBooleanRows.of_slices (width := 4) (by decide)
  intro i within
  change i<42 at within
  rw [show order 21+1=166 by decide]
  have alternatives :
    i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨
    i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨
    i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨
    i=24 ∨ i=25 ∨ i=26 ∨ i=27 ∨ i=28 ∨ i=29 ∨ i=30 ∨ i=31 ∨
    i=32 ∨ i=33 ∨ i=34 ∨ i=35 ∨ i=36 ∨ i=37 ∨ i=38 ∨ i=39 ∨
    i=40 ∨ i=41 := by omega
  rcases alternatives with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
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

theorem profile : Nonempty (Schedule 21) :=
  from_rows 21 rfl values degrees links thresholds widths evidence rows (by decide)

#print axioms profile
end Erdos556External.TeamC42Data
