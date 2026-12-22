module
import all TeamC46Tables

namespace Erdos556External.TeamC46Data

open TeamC46Rows TeamC46Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_124 : row 23 values degrees links thresholds widths evidence 124=true := by decide +kernel
private theorem row_125 : row 23 values degrees links thresholds widths evidence 125=true := by decide +kernel
private theorem row_126 : row 23 values degrees links thresholds widths evidence 126=true := by decide +kernel
private theorem row_127_cut_0 : checksCut values 127 (degrees 127) 0 evidence=true := by decide +kernel
private theorem row_127_cut_1 : checksCut values 127 (degrees 127) 1 evidence=true := by decide +kernel
private theorem row_127_cut_2 : checksCut values 127 (degrees 127) 2 evidence=true := by decide +kernel
private theorem row_127_cut_3 : checksCut values 127 (degrees 127) 3 evidence=true := by decide +kernel
private theorem row_127_cut_4 : checksCut values 127 (degrees 127) 4 evidence=true := by decide +kernel
private theorem row_127_cut_5 : checksCut values 127 (degrees 127) 5 evidence=true := by decide +kernel
private theorem row_127_cut_6 : checksCut values 127 (degrees 127) 6 evidence=true := by decide +kernel
private theorem row_127_cut_7 : checksCut values 127 (degrees 127) 7 evidence=true := by decide +kernel
private theorem row_127_cut_8 : checksCut values 127 (degrees 127) 8 evidence=true := by decide +kernel
private theorem row_127_cut_9 : checksCut values 127 (degrees 127) 9 evidence=true := by decide +kernel
private theorem row_127_cut_10 : checksCut values 127 (degrees 127) 10 evidence=true := by decide +kernel
private theorem row_127_cut_11 : checksCut values 127 (degrees 127) 11 evidence=true := by decide +kernel
private theorem row_127_cut_12 : checksCut values 127 (degrees 127) 12 evidence=true := by decide +kernel
private theorem row_127_cut_13 : checksCut values 127 (degrees 127) 13 evidence=true := by decide +kernel
private theorem row_127_cut_14 : checksCut values 127 (degrees 127) 14 evidence=true := by decide +kernel
private theorem row_127_cut_15 : checksCut values 127 (degrees 127) 15 evidence=true := by decide +kernel
private theorem row_127_cut_16 : checksCut values 127 (degrees 127) 16 evidence=true := by decide +kernel
private theorem row_127_cut_17 : checksCut values 127 (degrees 127) 17 evidence=true := by decide +kernel
private theorem row_127_cut_18 : checksCut values 127 (degrees 127) 18 evidence=true := by decide +kernel
private theorem row_127_cut_19 : checksCut values 127 (degrees 127) 19 evidence=true := by decide +kernel
private theorem row_127_cut_20 : checksCut values 127 (degrees 127) 20 evidence=true := by decide +kernel
private theorem row_127_cut_21 : checksCut values 127 (degrees 127) 21 evidence=true := by decide +kernel
private theorem row_127_cut_22 : checksCut values 127 (degrees 127) 22 evidence=true := by decide +kernel

private theorem row_127_cuts :
    (List.range (links 127)).all (fun t=>checksCut values 127 (degrees 127) t evidence)=true := by
  apply List.all_eq_true.mpr
  intro t present
  have bound := List.mem_range.mp present
  have exactLinks : links 127=23 := by decide
  rw [exactLinks] at bound
  have options : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 ∨ t=12 ∨ t=13 ∨ t=14 ∨ t=15 ∨ t=16 ∨ t=17 ∨ t=18 ∨ t=19 ∨ t=20 ∨ t=21 ∨ t=22 := by omega
  rcases options with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row_127_cut_0
  · exact row_127_cut_1
  · exact row_127_cut_2
  · exact row_127_cut_3
  · exact row_127_cut_4
  · exact row_127_cut_5
  · exact row_127_cut_6
  · exact row_127_cut_7
  · exact row_127_cut_8
  · exact row_127_cut_9
  · exact row_127_cut_10
  · exact row_127_cut_11
  · exact row_127_cut_12
  · exact row_127_cut_13
  · exact row_127_cut_14
  · exact row_127_cut_15
  · exact row_127_cut_16
  · exact row_127_cut_17
  · exact row_127_cut_18
  · exact row_127_cut_19
  · exact row_127_cut_20
  · exact row_127_cut_21
  · exact row_127_cut_22

private theorem row_127 : row 23 values degrees links thresholds widths evidence 127=true := by
  unfold row
  rw [ite_eq_right (by decide),ite_eq_right (by decide),ite_eq_right (by decide),row_127_cuts]
  decide +kernel


theorem slice_31 : FiniteBooleanRows.slice 182 4 (row 23 values degrees links thresholds widths evidence) 31=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  change (if 4*31+j<182 then row 23 values degrees links thresholds widths evidence (4*31+j) else true)=true
  rcases cases with rfl|rfl|rfl|rfl
  · rw [show 4*31+0=124 by rfl,ite_eq_left (by decide : 124<182)]
    exact row_124
  · rw [show 4*31+1=125 by rfl,ite_eq_left (by decide : 125<182)]
    exact row_125
  · rw [show 4*31+2=126 by rfl,ite_eq_left (by decide : 126<182)]
    exact row_126
  · rw [show 4*31+3=127 by rfl,ite_eq_left (by decide : 127<182)]
    exact row_127

end Erdos556External.TeamC46Data
