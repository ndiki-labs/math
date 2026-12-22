module
import all TeamC46OrderProof92
import all TeamC46OrderProof93
import all TeamC46OrderProof94
import all TeamC46OrderProof95
import all TeamC46Tables

namespace Erdos556External.TeamC46Data

open TeamC46Rows TeamC46Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0


theorem slice_23 : FiniteBooleanRows.slice 182 4 (row 23 values degrees links thresholds widths evidence) 23=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  change (if 4*23+j<182 then row 23 values degrees links thresholds widths evidence (4*23+j) else true)=true
  rcases cases with rfl|rfl|rfl|rfl
  · rw [show 4*23+0=92 by rfl,ite_eq_left (by decide : 92<182)]
    exact row_92
  · rw [show 4*23+1=93 by rfl,ite_eq_left (by decide : 93<182)]
    exact row_93
  · rw [show 4*23+2=94 by rfl,ite_eq_left (by decide : 94<182)]
    exact row_94
  · rw [show 4*23+3=95 by rfl,ite_eq_left (by decide : 95<182)]
    exact row_95

end Erdos556External.TeamC46Data
