module
import all TeamC46Tables

namespace Erdos556External.TeamC46Data

open TeamC46Rows TeamC46Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_140_cut_0 : checksCut values 140 (degrees 140) 0 evidence=true := by decide +kernel
private theorem row_140_cut_1 : checksCut values 140 (degrees 140) 1 evidence=true := by decide +kernel
private theorem row_140_cut_2 : checksCut values 140 (degrees 140) 2 evidence=true := by decide +kernel
private theorem row_140_cut_3 : checksCut values 140 (degrees 140) 3 evidence=true := by decide +kernel
private theorem row_140_cut_4 : checksCut values 140 (degrees 140) 4 evidence=true := by decide +kernel
private theorem row_140_cut_5 : checksCut values 140 (degrees 140) 5 evidence=true := by decide +kernel
private theorem row_140_cut_6 : checksCut values 140 (degrees 140) 6 evidence=true := by decide +kernel
private theorem row_140_cut_7 : checksCut values 140 (degrees 140) 7 evidence=true := by decide +kernel
private theorem row_140_cut_8 : checksCut values 140 (degrees 140) 8 evidence=true := by decide +kernel
private theorem row_140_cut_9 : checksCut values 140 (degrees 140) 9 evidence=true := by decide +kernel
private theorem row_140_cut_10 : checksCut values 140 (degrees 140) 10 evidence=true := by decide +kernel
private theorem row_140_cut_11 : checksCut values 140 (degrees 140) 11 evidence=true := by decide +kernel
private theorem row_140_cut_12 : checksCut values 140 (degrees 140) 12 evidence=true := by decide +kernel
private theorem row_140_cut_13 : checksCut values 140 (degrees 140) 13 evidence=true := by decide +kernel
private theorem row_140_cut_14 : checksCut values 140 (degrees 140) 14 evidence=true := by decide +kernel
private theorem row_140_cut_15 : checksCut values 140 (degrees 140) 15 evidence=true := by decide +kernel
private theorem row_140_cut_16 : checksCut values 140 (degrees 140) 16 evidence=true := by decide +kernel
private theorem row_140_cut_17 : checksCut values 140 (degrees 140) 17 evidence=true := by decide +kernel
private theorem row_140_cut_18 : checksCut values 140 (degrees 140) 18 evidence=true := by decide +kernel
private theorem row_140_cut_19 : checksCut values 140 (degrees 140) 19 evidence=true := by decide +kernel
private theorem row_140_cut_20 : checksCut values 140 (degrees 140) 20 evidence=true := by decide +kernel
private theorem row_140_cut_21 : checksCut values 140 (degrees 140) 21 evidence=true := by decide +kernel
private theorem row_140_cut_22 : checksCut values 140 (degrees 140) 22 evidence=true := by decide +kernel
private theorem row_140_cut_23 : checksCut values 140 (degrees 140) 23 evidence=true := by decide +kernel
private theorem row_140_cut_24 : checksCut values 140 (degrees 140) 24 evidence=true := by decide +kernel
private theorem row_140_cut_25 : checksCut values 140 (degrees 140) 25 evidence=true := by decide +kernel

private theorem row_140_cuts :
    (List.range (links 140)).all (fun t=>checksCut values 140 (degrees 140) t evidence)=true := by
  apply List.all_eq_true.mpr
  intro t present
  have bound := List.mem_range.mp present
  have exactLinks : links 140=26 := by decide
  rw [exactLinks] at bound
  have options : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 ∨ t=12 ∨ t=13 ∨ t=14 ∨ t=15 ∨ t=16 ∨ t=17 ∨ t=18 ∨ t=19 ∨ t=20 ∨ t=21 ∨ t=22 ∨ t=23 ∨ t=24 ∨ t=25 := by omega
  rcases options with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row_140_cut_0
  · exact row_140_cut_1
  · exact row_140_cut_2
  · exact row_140_cut_3
  · exact row_140_cut_4
  · exact row_140_cut_5
  · exact row_140_cut_6
  · exact row_140_cut_7
  · exact row_140_cut_8
  · exact row_140_cut_9
  · exact row_140_cut_10
  · exact row_140_cut_11
  · exact row_140_cut_12
  · exact row_140_cut_13
  · exact row_140_cut_14
  · exact row_140_cut_15
  · exact row_140_cut_16
  · exact row_140_cut_17
  · exact row_140_cut_18
  · exact row_140_cut_19
  · exact row_140_cut_20
  · exact row_140_cut_21
  · exact row_140_cut_22
  · exact row_140_cut_23
  · exact row_140_cut_24
  · exact row_140_cut_25

private theorem row_140 : row 23 values degrees links thresholds widths evidence 140=true := by
  unfold row
  rw [ite_eq_right (by decide),ite_eq_right (by decide),ite_eq_right (by decide),row_140_cuts]
  decide +kernel

private theorem row_141 : row 23 values degrees links thresholds widths evidence 141=true := by decide +kernel
private theorem row_142 : row 23 values degrees links thresholds widths evidence 142=true := by decide +kernel
private theorem row_143 : row 23 values degrees links thresholds widths evidence 143=true := by decide +kernel

theorem slice_35 : FiniteBooleanRows.slice 182 4 (row 23 values degrees links thresholds widths evidence) 35=true := by
  unfold FiniteBooleanRows.slice
  apply List.all_eq_true.mpr
  intro j member
  have position := List.mem_range.mp member
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  change (if 4*35+j<182 then row 23 values degrees links thresholds widths evidence (4*35+j) else true)=true
  rcases cases with rfl|rfl|rfl|rfl
  · rw [show 4*35+0=140 by rfl,ite_eq_left (by decide : 140<182)]
    exact row_140
  · rw [show 4*35+1=141 by rfl,ite_eq_left (by decide : 141<182)]
    exact row_141
  · rw [show 4*35+2=142 by rfl,ite_eq_left (by decide : 142<182)]
    exact row_142
  · rw [show 4*35+3=143 by rfl,ite_eq_left (by decide : 143<182)]
    exact row_143

end Erdos556External.TeamC46Data
