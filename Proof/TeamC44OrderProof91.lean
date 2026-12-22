module
import all TeamC44RowCoverage
import all TeamC44Tables

namespace Erdos556External.TeamC44Data

open TeamC44Rows TeamC44Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_91_cut_0 : checksCut values 91 (degrees 91) 0 evidence=true := by decide +kernel
private theorem row_91_cut_1 : checksCut values 91 (degrees 91) 1 evidence=true := by decide +kernel
private theorem row_91_cut_2 : checksCut values 91 (degrees 91) 2 evidence=true := by decide +kernel
private theorem row_91_cut_3 : checksCut values 91 (degrees 91) 3 evidence=true := by decide +kernel
private theorem row_91_cut_4 : checksCut values 91 (degrees 91) 4 evidence=true := by decide +kernel
private theorem row_91_cut_5 : checksCut values 91 (degrees 91) 5 evidence=true := by decide +kernel
private theorem row_91_cut_6 : checksCut values 91 (degrees 91) 6 evidence=true := by decide +kernel
private theorem row_91_cut_7 : checksCut values 91 (degrees 91) 7 evidence=true := by decide +kernel
private theorem row_91_cut_8 : checksCut values 91 (degrees 91) 8 evidence=true := by decide +kernel
private theorem row_91_cut_9 : checksCut values 91 (degrees 91) 9 evidence=true := by decide +kernel
private theorem row_91_cut_10 : checksCut values 91 (degrees 91) 10 evidence=true := by decide +kernel
private theorem row_91_cut_11 : checksCut values 91 (degrees 91) 11 evidence=true := by decide +kernel
private theorem row_91_cut_12 : checksCut values 91 (degrees 91) 12 evidence=true := by decide +kernel
private theorem row_91_cut_13 : checksCut values 91 (degrees 91) 13 evidence=true := by decide +kernel
private theorem row_91_cut_14 : checksCut values 91 (degrees 91) 14 evidence=true := by decide +kernel
private theorem row_91_cut_15 : checksCut values 91 (degrees 91) 15 evidence=true := by decide +kernel
private theorem evidence_91_16_46 :
    TeamC44CutCheck.reflects values 91 (degrees 91) 16 46 (91+16-46) (evidence 91 16 46)=true := by decide +kernel
private theorem evidence_91_16_47 :
    TeamC44CutCheck.reflects values 91 (degrees 91) 16 47 (91+16-47) (evidence 91 16 47)=true := by decide +kernel
private theorem row_91_cut_16 : checksCut values 91 (degrees 91) 16 evidence=true := by
  apply TeamC44RowCoverage.checksCut_of_exceptions values 91 (degrees 91) 16 evidence [46, 47] (by decide +kernel)
  intro a member
  have cases : a=46 ∨ a=47 := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using member
  rcases cases with rfl|rfl
  · exact evidence_91_16_46
  · exact evidence_91_16_47
private theorem evidence_91_17_46 :
    TeamC44CutCheck.reflects values 91 (degrees 91) 17 46 (91+17-46) (evidence 91 17 46)=true := by decide +kernel
private theorem evidence_91_17_47 :
    TeamC44CutCheck.reflects values 91 (degrees 91) 17 47 (91+17-47) (evidence 91 17 47)=true := by decide +kernel
private theorem evidence_91_17_48 :
    TeamC44CutCheck.reflects values 91 (degrees 91) 17 48 (91+17-48) (evidence 91 17 48)=true := by decide +kernel
private theorem row_91_cut_17 : checksCut values 91 (degrees 91) 17 evidence=true := by
  apply TeamC44RowCoverage.checksCut_of_exceptions values 91 (degrees 91) 17 evidence [46, 47, 48] (by decide +kernel)
  intro a member
  have cases : a=46 ∨ a=47 ∨ a=48 := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using member
  rcases cases with rfl|rfl|rfl
  · exact evidence_91_17_46
  · exact evidence_91_17_47
  · exact evidence_91_17_48

private theorem row_91_cuts :
    (List.range (links 91)).all (fun t=>checksCut values 91 (degrees 91) t evidence)=true := by
  apply List.all_eq_true.mpr
  intro t present
  have bound := List.mem_range.mp present
  have exactLinks : links 91=18 := by decide
  rw [exactLinks] at bound
  have options : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 ∨ t=12 ∨ t=13 ∨ t=14 ∨ t=15 ∨ t=16 ∨ t=17 := by omega
  rcases options with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row_91_cut_0
  · exact row_91_cut_1
  · exact row_91_cut_2
  · exact row_91_cut_3
  · exact row_91_cut_4
  · exact row_91_cut_5
  · exact row_91_cut_6
  · exact row_91_cut_7
  · exact row_91_cut_8
  · exact row_91_cut_9
  · exact row_91_cut_10
  · exact row_91_cut_11
  · exact row_91_cut_12
  · exact row_91_cut_13
  · exact row_91_cut_14
  · exact row_91_cut_15
  · exact row_91_cut_16
  · exact row_91_cut_17

theorem row_91 : row 22 values degrees links thresholds widths evidence 91=true := by
  unfold row
  rw [ite_eq_right (by decide),ite_eq_right (by decide),ite_eq_right (by decide),row_91_cuts]
  decide +kernel


end Erdos556External.TeamC44Data
