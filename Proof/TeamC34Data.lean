module
import all TeamC34RowsSmall
import all TeamC34RowsSlice17
import all TeamC34RowsSlice18
import all TeamC34RowsSlice19
import all TeamC34RowsSlice20
import all TeamC34RowsSlice21
import all TeamC34RowsSlice22
import all TeamC34RowsSlice23
import all TeamC34RowsSlice24
import all TeamC34RowsSlice25
import all TeamC34RowsSlice26
import all TeamC34RowsSlice27
import all TeamC34RowsSlice28
import all TeamC34RowsSlice29
import all TeamC34RowsSlice30
import all TeamC34RowsSlice31
import all TeamC34RowsSlice32
import all TeamC34RowsSlice33
import all TeamC34Tables

namespace Erdos556External.TeamC34Data

open TeamC34Rows TeamC34Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem rows : (List.range (order 17+1)).all (row 17 values degrees links thresholds widths evidence)=true := by
  apply FiniteBooleanRows.of_slices (width := 4) (by decide)
  intro i within
  change i<34 at within
  rw [show order 17+1=134 by decide]
  have alternatives :
    i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨
    i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨
    i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨
    i=24 ∨ i=25 ∨ i=26 ∨ i=27 ∨ i=28 ∨ i=29 ∨ i=30 ∨ i=31 ∨
    i=32 ∨ i=33 := by omega
  rcases alternatives with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

theorem profile : Nonempty (Schedule 17) :=
  from_rows 17 rfl values degrees links thresholds widths evidence rows (by decide)

#print axioms profile
end Erdos556External.TeamC34Data
