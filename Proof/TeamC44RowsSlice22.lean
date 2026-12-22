module
import all TeamC44OrderProof88
import all TeamC44OrderProof89
import all TeamC44OrderProof90
import all TeamC44OrderProof91
import all TeamC44RowCoverage
import all TeamC44Tables

namespace Erdos556External.TeamC44Data

open TeamC44Rows TeamC44Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0


theorem slice_22 : FiniteBooleanRows.slice 174 4 (row 22 values degrees links thresholds widths evidence) 22=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  change (if 4*22+j<174 then row 22 values degrees links thresholds widths evidence (4*22+j) else true)=true
  rcases cases with rfl|rfl|rfl|rfl
  · rw [show 4*22+0=88 by rfl,ite_eq_left (by decide : 88<174)]
    exact row_88
  · rw [show 4*22+1=89 by rfl,ite_eq_left (by decide : 89<174)]
    exact row_89
  · rw [show 4*22+2=90 by rfl,ite_eq_left (by decide : 90<174)]
    exact row_90
  · rw [show 4*22+3=91 by rfl,ite_eq_left (by decide : 91<174)]
    exact row_91

end Erdos556External.TeamC44Data
