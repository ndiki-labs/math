module
import all TeamC34Tables

namespace Erdos556External.TeamC34Data

open TeamC34Rows TeamC34Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_80 : row 17 values degrees links thresholds widths evidence 80=true := by decide +kernel
private theorem row_81 : row 17 values degrees links thresholds widths evidence 81=true := by decide +kernel
private theorem row_82 : row 17 values degrees links thresholds widths evidence 82=true := by decide +kernel
private theorem row_83 : row 17 values degrees links thresholds widths evidence 83=true := by decide +kernel

theorem slice_20 : FiniteBooleanRows.slice 134 4 (row 17 values degrees links thresholds widths evidence) 20=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  change (if 4*20+j<134 then row 17 values degrees links thresholds widths evidence (4*20+j) else true)=true
  rcases cases with rfl|rfl|rfl|rfl
  · rw [show 4*20+0=80 by rfl,ite_eq_left (by decide : 80<134)]
    exact row_80
  · rw [show 4*20+1=81 by rfl,ite_eq_left (by decide : 81<134)]
    exact row_81
  · rw [show 4*20+2=82 by rfl,ite_eq_left (by decide : 82<134)]
    exact row_82
  · rw [show 4*20+3=83 by rfl,ite_eq_left (by decide : 83<134)]
    exact row_83

end Erdos556External.TeamC34Data
