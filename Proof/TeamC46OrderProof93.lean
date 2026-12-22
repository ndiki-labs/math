module
import all TeamC46Tables

namespace Erdos556External.TeamC46Data

open TeamC46Rows TeamC46Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_93_cut_0 : checksCut values 93 (degrees 93) 0 evidence=true := by decide +kernel
private theorem row_93_cut_1 : checksCut values 93 (degrees 93) 1 evidence=true := by decide +kernel
private theorem row_93_cut_2 : checksCut values 93 (degrees 93) 2 evidence=true := by decide +kernel
private theorem row_93_cut_3 : checksCut values 93 (degrees 93) 3 evidence=true := by decide +kernel
private theorem row_93_cut_4 : checksCut values 93 (degrees 93) 4 evidence=true := by decide +kernel
private theorem row_93_cut_5 : checksCut values 93 (degrees 93) 5 evidence=true := by decide +kernel
private theorem row_93_cut_6 : checksCut values 93 (degrees 93) 6 evidence=true := by decide +kernel
private theorem row_93_cut_7 : checksCut values 93 (degrees 93) 7 evidence=true := by decide +kernel
private theorem row_93_cut_8 : checksCut values 93 (degrees 93) 8 evidence=true := by decide +kernel
private theorem row_93_cut_9 : checksCut values 93 (degrees 93) 9 evidence=true := by decide +kernel
private theorem row_93_cut_10 : checksCut values 93 (degrees 93) 10 evidence=true := by decide +kernel
private theorem row_93_cut_11 : checksCut values 93 (degrees 93) 11 evidence=true := by decide +kernel
private theorem row_93_cut_12 : checksCut values 93 (degrees 93) 12 evidence=true := by decide +kernel
private theorem row_93_cut_13 : checksCut values 93 (degrees 93) 13 evidence=true := by decide +kernel
private theorem row_93_cut_14 : checksCut values 93 (degrees 93) 14 evidence=true := by decide +kernel
private theorem row_93_cut_15 : checksCut values 93 (degrees 93) 15 evidence=true := by decide +kernel
private theorem row_93_cut_16 : checksCut values 93 (degrees 93) 16 evidence=true := by decide +kernel
private theorem row_93_cut_17 : checksCut values 93 (degrees 93) 17 evidence=true := by decide +kernel

private theorem row_93_cuts :
    (List.range (links 93)).all (fun t=>checksCut values 93 (degrees 93) t evidence)=true := by
  apply List.all_eq_true.mpr
  intro t present
  have bound := List.mem_range.mp present
  have exactLinks : links 93=18 := by decide
  rw [exactLinks] at bound
  have options : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 ∨ t=12 ∨ t=13 ∨ t=14 ∨ t=15 ∨ t=16 ∨ t=17 := by omega
  rcases options with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row_93_cut_0
  · exact row_93_cut_1
  · exact row_93_cut_2
  · exact row_93_cut_3
  · exact row_93_cut_4
  · exact row_93_cut_5
  · exact row_93_cut_6
  · exact row_93_cut_7
  · exact row_93_cut_8
  · exact row_93_cut_9
  · exact row_93_cut_10
  · exact row_93_cut_11
  · exact row_93_cut_12
  · exact row_93_cut_13
  · exact row_93_cut_14
  · exact row_93_cut_15
  · exact row_93_cut_16
  · exact row_93_cut_17

theorem row_93 : row 23 values degrees links thresholds widths evidence 93=true := by
  unfold row
  rw [ite_eq_right (by decide),ite_eq_right (by decide),ite_eq_right (by decide),row_93_cuts]
  decide +kernel


end Erdos556External.TeamC46Data
