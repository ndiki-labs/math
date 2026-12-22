module
import all TeamC30CutEarly
import all TeamC30CutSlice15
import all TeamC30CutSlice16
import all TeamC30CutSlice17
import all TeamC30CutSlice18
import all TeamC30CutSlice19
import all TeamC30CutSlice20
import all TeamC30CutSlice21
import all TeamC30CutSlice22
import all TeamC30CutSlice23
import all TeamC30CutSlice24
import all TeamC30CutSlice25
import all TeamC30CutSlice26
import all TeamC30CutSlice27
import all TeamC30CutSlice28
import all TeamC30CutSlice29

namespace Erdos556External.TeamC30CutData

open TeamC30CutRows
set_option autoImplicit false
set_option maxHeartbeats 900000

private theorem span (i j : Nat) (lower : 15 ≤ i) (upper : i ≤ 29) (within : j < 4) :
    (if 4*i+j < 118 then row (4*i+j) else true)=true := by
  have cases : i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨ i=24 ∨ i=25 ∨ i=26 ∨ i=27 ∨ i=28 ∨ i=29 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact slice_15 j within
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

theorem rows_pass : (List.range 118).all row=true := by
  apply List.all_eq_true.mpr
  intro s member
  have below : s < 118 := List.mem_range.mp member
  by_cases early : s < 60
  · exact TeamC30CutEarly.at_order s early
  let i := s/4
  let j := s%4
  have within : j < 4 := Nat.mod_lt _ (by decide)
  have restore : 4*i+j=s := Nat.div_add_mod s 4
  have lower : 15 ≤ i := by dsimp [i]; omega
  have upper : i ≤ 29 := by dsimp [i]; omega
  have details := span i j lower upper within
  simpa only [restore,ite_eq_left below] using details

end Erdos556External.TeamC30CutData
