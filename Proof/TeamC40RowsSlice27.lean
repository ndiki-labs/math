module
import all TeamC40Tables

namespace Erdos556External.TeamC40Data

open TeamC40Rows TeamC40Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_108 : row 20 values degrees links thresholds widths evidence 108=true := by decide +kernel
private theorem row_109 : row 20 values degrees links thresholds widths evidence 109=true := by decide +kernel
private theorem row_110 : row 20 values degrees links thresholds widths evidence 110=true := by decide +kernel
private theorem row_111 : row 20 values degrees links thresholds widths evidence 111=true := by decide +kernel

theorem slice_27 : FiniteBooleanRows.slice 158 4 (row 20 values degrees links thresholds widths evidence) 27=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  change (if 4*27+j<158 then row 20 values degrees links thresholds widths evidence (4*27+j) else true)=true
  rcases cases with rfl|rfl|rfl|rfl
  · rw [show 4*27+0=108 by rfl,ite_eq_left (by decide : 108<158)]
    exact row_108
  · rw [show 4*27+1=109 by rfl,ite_eq_left (by decide : 109<158)]
    exact row_109
  · rw [show 4*27+2=110 by rfl,ite_eq_left (by decide : 110<158)]
    exact row_110
  · rw [show 4*27+3=111 by rfl,ite_eq_left (by decide : 111<158)]
    exact row_111

end Erdos556External.TeamC40Data
