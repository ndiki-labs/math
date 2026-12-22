module
import all TeamC36Tables

namespace Erdos556External.TeamC36Data

open TeamC36Rows TeamC36Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_140 : row 18 values degrees links thresholds widths evidence 140=true := by decide +kernel
private theorem row_141 : row 18 values degrees links thresholds widths evidence 141=true := by decide +kernel

theorem slice_35 : FiniteBooleanRows.slice 142 4 (row 18 values degrees links thresholds widths evidence) 35=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  change (if 4*35+j<142 then row 18 values degrees links thresholds widths evidence (4*35+j) else true)=true
  rcases cases with rfl|rfl|rfl|rfl
  · rw [show 4*35+0=140 by rfl,ite_eq_left (by decide : 140<142)]
    exact row_140
  · rw [show 4*35+1=141 by rfl,ite_eq_left (by decide : 141<142)]
    exact row_141
  · rw [show 4*35+2=142 by rfl,ite_eq_right (by decide : ¬142<142)]
  · rw [show 4*35+3=143 by rfl,ite_eq_right (by decide : ¬143<142)]

end Erdos556External.TeamC36Data
