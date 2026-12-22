module
import all TeamC46Tables

namespace Erdos556External.TeamC46Data

open TeamC46Rows TeamC46Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_120 : row 23 values degrees links thresholds widths evidence 120=true := by decide +kernel
private theorem row_121 : row 23 values degrees links thresholds widths evidence 121=true := by decide +kernel
private theorem row_122_cut_0 : checksCut values 122 (degrees 122) 0 evidence=true := by decide +kernel
private theorem row_122_cut_1 : checksCut values 122 (degrees 122) 1 evidence=true := by decide +kernel
private theorem row_122_cut_2 : checksCut values 122 (degrees 122) 2 evidence=true := by decide +kernel
private theorem row_122_cut_3 : checksCut values 122 (degrees 122) 3 evidence=true := by decide +kernel
private theorem row_122_cut_4 : checksCut values 122 (degrees 122) 4 evidence=true := by decide +kernel
private theorem row_122_cut_5 : checksCut values 122 (degrees 122) 5 evidence=true := by decide +kernel
private theorem row_122_cut_6 : checksCut values 122 (degrees 122) 6 evidence=true := by decide +kernel
private theorem row_122_cut_7 : checksCut values 122 (degrees 122) 7 evidence=true := by decide +kernel
private theorem row_122_cut_8 : checksCut values 122 (degrees 122) 8 evidence=true := by decide +kernel
private theorem row_122_cut_9 : checksCut values 122 (degrees 122) 9 evidence=true := by decide +kernel
private theorem row_122_cut_10 : checksCut values 122 (degrees 122) 10 evidence=true := by decide +kernel
private theorem row_122_cut_11 : checksCut values 122 (degrees 122) 11 evidence=true := by decide +kernel
private theorem row_122_cut_12 : checksCut values 122 (degrees 122) 12 evidence=true := by decide +kernel
private theorem row_122_cut_13 : checksCut values 122 (degrees 122) 13 evidence=true := by decide +kernel
private theorem row_122_cut_14 : checksCut values 122 (degrees 122) 14 evidence=true := by decide +kernel
private theorem row_122_cut_15 : checksCut values 122 (degrees 122) 15 evidence=true := by decide +kernel
private theorem row_122_cut_16 : checksCut values 122 (degrees 122) 16 evidence=true := by decide +kernel
private theorem row_122_cut_17 : checksCut values 122 (degrees 122) 17 evidence=true := by decide +kernel
private theorem row_122_cut_18 : checksCut values 122 (degrees 122) 18 evidence=true := by decide +kernel
private theorem row_122_cut_19 : checksCut values 122 (degrees 122) 19 evidence=true := by decide +kernel
private theorem row_122_cut_20 : checksCut values 122 (degrees 122) 20 evidence=true := by decide +kernel

private theorem row_122_cuts :
    (List.range (links 122)).all (fun t=>checksCut values 122 (degrees 122) t evidence)=true := by
  apply List.all_eq_true.mpr
  intro t present
  have bound := List.mem_range.mp present
  have exactLinks : links 122=21 := by decide
  rw [exactLinks] at bound
  have options : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 ∨ t=12 ∨ t=13 ∨ t=14 ∨ t=15 ∨ t=16 ∨ t=17 ∨ t=18 ∨ t=19 ∨ t=20 := by omega
  rcases options with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row_122_cut_0
  · exact row_122_cut_1
  · exact row_122_cut_2
  · exact row_122_cut_3
  · exact row_122_cut_4
  · exact row_122_cut_5
  · exact row_122_cut_6
  · exact row_122_cut_7
  · exact row_122_cut_8
  · exact row_122_cut_9
  · exact row_122_cut_10
  · exact row_122_cut_11
  · exact row_122_cut_12
  · exact row_122_cut_13
  · exact row_122_cut_14
  · exact row_122_cut_15
  · exact row_122_cut_16
  · exact row_122_cut_17
  · exact row_122_cut_18
  · exact row_122_cut_19
  · exact row_122_cut_20

private theorem row_122 : row 23 values degrees links thresholds widths evidence 122=true := by
  unfold row
  rw [ite_eq_right (by decide),ite_eq_right (by decide),ite_eq_right (by decide),row_122_cuts]
  decide +kernel

private theorem row_123 : row 23 values degrees links thresholds widths evidence 123=true := by decide +kernel

theorem slice_30 : FiniteBooleanRows.slice 182 4 (row 23 values degrees links thresholds widths evidence) 30=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  change (if 4*30+j<182 then row 23 values degrees links thresholds widths evidence (4*30+j) else true)=true
  rcases cases with rfl|rfl|rfl|rfl
  · rw [show 4*30+0=120 by rfl,ite_eq_left (by decide : 120<182)]
    exact row_120
  · rw [show 4*30+1=121 by rfl,ite_eq_left (by decide : 121<182)]
    exact row_121
  · rw [show 4*30+2=122 by rfl,ite_eq_left (by decide : 122<182)]
    exact row_122
  · rw [show 4*30+3=123 by rfl,ite_eq_left (by decide : 123<182)]
    exact row_123

end Erdos556External.TeamC46Data
