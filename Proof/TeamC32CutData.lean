module
import all TeamC32CutSlice16
import all TeamC32CutSlice17
import all TeamC32CutSlice18
import all TeamC32CutSlice19
import all TeamC32CutSlice20
import all TeamC32CutSlice21
import all TeamC32CutSlice22
import all TeamC32CutSlice23
import all TeamC32CutSlice24
import all TeamC32CutSlice25
import all TeamC32CutSlice26
import all TeamC32CutSlice27
import all TeamC32CutSlice28
import all TeamC32CutSlice29
import all TeamC32CutSlice30
import all TeamC32CutSlice31

namespace Erdos556External.TeamC32CutData

open TeamC32CutRows TeamC32CutTables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem early : (List.range 64).all row=true := by decide +kernel

private theorem rows : (List.range 126).all row=true := by
  apply FiniteBooleanRows.of_slices (width:=4) (by decide)
  intro i bound
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have within : j<4 := List.mem_range.mp member
  change (if 4*i+j<126 then row (4*i+j) else true)=true
  change i<32 at bound
  by_cases small : i<16
  · have index : 4*i+j<64 := by omega
    rw [ite_eq_left (by omega : 4*i+j<126)]
    exact List.all_eq_true.mp early (4*i+j) (List.mem_range.mpr index)
  have cases : i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨ i=24 ∨ i=25 ∨ i=26 ∨ i=27 ∨ i=28 ∨ i=29 ∨ i=30 ∨ i=31 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact slice_16 j within
  · exact slice_17 j within
  · exact slice_18 j within
  · exact slice_19 j within
  · exact slice_20 j within
  · exact slice_21 j within
  · exact slice_22 j within
  · exact slice_23 j within
  · exact slice_24 j within
  · exact slice_25 j within
  · exact slice_26 j within
  · exact slice_27 j within
  · exact slice_28 j within
  · exact slice_29 j within
  · exact slice_30 j within
  · exact slice_31 j within

def profile : TeamC32Profile.Profile 16 :=
  from_rows rows (by decide +kernel)

#print axioms profile
end Erdos556External.TeamC32CutData
