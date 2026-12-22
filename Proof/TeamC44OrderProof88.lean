module
import all TeamC44RowCoverage
import all TeamC44Tables

namespace Erdos556External.TeamC44Data

open TeamC44Rows TeamC44Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_88_cut_0 : checksCut values 88 (degrees 88) 0 evidence=true := by decide +kernel
private theorem row_88_cut_1 : checksCut values 88 (degrees 88) 1 evidence=true := by decide +kernel
private theorem row_88_cut_2 : checksCut values 88 (degrees 88) 2 evidence=true := by decide +kernel
private theorem row_88_cut_3 : checksCut values 88 (degrees 88) 3 evidence=true := by decide +kernel
private theorem row_88_cut_4 : checksCut values 88 (degrees 88) 4 evidence=true := by decide +kernel
private theorem row_88_cut_5 : checksCut values 88 (degrees 88) 5 evidence=true := by decide +kernel
private theorem row_88_cut_6 : checksCut values 88 (degrees 88) 6 evidence=true := by decide +kernel
private theorem row_88_cut_7 : checksCut values 88 (degrees 88) 7 evidence=true := by decide +kernel
private theorem row_88_cut_8 : checksCut values 88 (degrees 88) 8 evidence=true := by decide +kernel
private theorem row_88_cut_9 : checksCut values 88 (degrees 88) 9 evidence=true := by decide +kernel
private theorem row_88_cut_10 : checksCut values 88 (degrees 88) 10 evidence=true := by decide +kernel
private theorem row_88_cut_11 : checksCut values 88 (degrees 88) 11 evidence=true := by decide +kernel
private theorem evidence_88_12_45 :
    TeamC44CutCheck.reflects values 88 (degrees 88) 12 45 (88+12-45) (evidence 88 12 45)=true := by decide +kernel
private theorem row_88_cut_12 : checksCut values 88 (degrees 88) 12 evidence=true := by
  apply TeamC44RowCoverage.checksCut_of_exceptions values 88 (degrees 88) 12 evidence [45] (by decide +kernel)
  intro a member
  have cases : a=45 := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using member
  rcases cases with rfl
  · exact evidence_88_12_45
private theorem evidence_88_13_45 :
    TeamC44CutCheck.reflects values 88 (degrees 88) 13 45 (88+13-45) (evidence 88 13 45)=true := by decide +kernel
private theorem evidence_88_13_46 :
    TeamC44CutCheck.reflects values 88 (degrees 88) 13 46 (88+13-46) (evidence 88 13 46)=true := by decide +kernel
private theorem evidence_88_13_47 :
    TeamC44CutCheck.reflects values 88 (degrees 88) 13 47 (88+13-47) (evidence 88 13 47)=true := by decide +kernel
private theorem row_88_cut_13 : checksCut values 88 (degrees 88) 13 evidence=true := by
  apply TeamC44RowCoverage.checksCut_of_exceptions values 88 (degrees 88) 13 evidence [45, 46, 47] (by decide +kernel)
  intro a member
  have cases : a=45 ∨ a=46 ∨ a=47 := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using member
  rcases cases with rfl|rfl|rfl
  · exact evidence_88_13_45
  · exact evidence_88_13_46
  · exact evidence_88_13_47
private theorem evidence_88_14_45 :
    TeamC44CutCheck.reflects values 88 (degrees 88) 14 45 (88+14-45) (evidence 88 14 45)=true := by decide +kernel
private theorem evidence_88_14_46 :
    TeamC44CutCheck.reflects values 88 (degrees 88) 14 46 (88+14-46) (evidence 88 14 46)=true := by decide +kernel
private theorem evidence_88_14_47 :
    TeamC44CutCheck.reflects values 88 (degrees 88) 14 47 (88+14-47) (evidence 88 14 47)=true := by decide +kernel
private theorem evidence_88_14_48 :
    TeamC44CutCheck.reflects values 88 (degrees 88) 14 48 (88+14-48) (evidence 88 14 48)=true := by decide +kernel
private theorem evidence_88_14_49 :
    TeamC44CutCheck.reflects values 88 (degrees 88) 14 49 (88+14-49) (evidence 88 14 49)=true := by decide +kernel
private theorem row_88_cut_14 : checksCut values 88 (degrees 88) 14 evidence=true := by
  apply TeamC44RowCoverage.checksCut_of_exceptions values 88 (degrees 88) 14 evidence [45, 46, 47, 48, 49] (by decide +kernel)
  intro a member
  have cases : a=45 ∨ a=46 ∨ a=47 ∨ a=48 ∨ a=49 := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using member
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · exact evidence_88_14_45
  · exact evidence_88_14_46
  · exact evidence_88_14_47
  · exact evidence_88_14_48
  · exact evidence_88_14_49
private theorem evidence_88_15_44 :
    TeamC44CutCheck.reflects values 88 (degrees 88) 15 44 (88+15-44) (evidence 88 15 44)=true := by decide +kernel
private theorem evidence_88_15_45 :
    TeamC44CutCheck.reflects values 88 (degrees 88) 15 45 (88+15-45) (evidence 88 15 45)=true := by decide +kernel
private theorem evidence_88_15_46 :
    TeamC44CutCheck.reflects values 88 (degrees 88) 15 46 (88+15-46) (evidence 88 15 46)=true := by decide +kernel
private theorem evidence_88_15_47 :
    TeamC44CutCheck.reflects values 88 (degrees 88) 15 47 (88+15-47) (evidence 88 15 47)=true := by decide +kernel
private theorem evidence_88_15_48 :
    TeamC44CutCheck.reflects values 88 (degrees 88) 15 48 (88+15-48) (evidence 88 15 48)=true := by decide +kernel
private theorem evidence_88_15_49 :
    TeamC44CutCheck.reflects values 88 (degrees 88) 15 49 (88+15-49) (evidence 88 15 49)=true := by decide +kernel
private theorem evidence_88_15_50 :
    TeamC44CutCheck.reflects values 88 (degrees 88) 15 50 (88+15-50) (evidence 88 15 50)=true := by decide +kernel
private theorem evidence_88_15_51 :
    TeamC44CutCheck.reflects values 88 (degrees 88) 15 51 (88+15-51) (evidence 88 15 51)=true := by decide +kernel
private theorem row_88_cut_15 : checksCut values 88 (degrees 88) 15 evidence=true := by
  apply TeamC44RowCoverage.checksCut_of_exceptions values 88 (degrees 88) 15 evidence [44, 45, 46, 47, 48, 49, 50, 51] (by decide +kernel)
  intro a member
  have cases : a=44 ∨ a=45 ∨ a=46 ∨ a=47 ∨ a=48 ∨ a=49 ∨ a=50 ∨ a=51 := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using member
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact evidence_88_15_44
  · exact evidence_88_15_45
  · exact evidence_88_15_46
  · exact evidence_88_15_47
  · exact evidence_88_15_48
  · exact evidence_88_15_49
  · exact evidence_88_15_50
  · exact evidence_88_15_51
private theorem evidence_88_16_44 :
    TeamC44CutCheck.reflects values 88 (degrees 88) 16 44 (88+16-44) (evidence 88 16 44)=true := by decide +kernel
private theorem evidence_88_16_45 :
    TeamC44CutCheck.reflects values 88 (degrees 88) 16 45 (88+16-45) (evidence 88 16 45)=true := by decide +kernel
private theorem evidence_88_16_46 :
    TeamC44CutCheck.reflects values 88 (degrees 88) 16 46 (88+16-46) (evidence 88 16 46)=true := by decide +kernel
private theorem evidence_88_16_47 :
    TeamC44CutCheck.reflects values 88 (degrees 88) 16 47 (88+16-47) (evidence 88 16 47)=true := by decide +kernel
private theorem evidence_88_16_48 :
    TeamC44CutCheck.reflects values 88 (degrees 88) 16 48 (88+16-48) (evidence 88 16 48)=true := by decide +kernel
private theorem evidence_88_16_49 :
    TeamC44CutCheck.reflects values 88 (degrees 88) 16 49 (88+16-49) (evidence 88 16 49)=true := by decide +kernel
private theorem evidence_88_16_50 :
    TeamC44CutCheck.reflects values 88 (degrees 88) 16 50 (88+16-50) (evidence 88 16 50)=true := by decide +kernel
private theorem evidence_88_16_51 :
    TeamC44CutCheck.reflects values 88 (degrees 88) 16 51 (88+16-51) (evidence 88 16 51)=true := by decide +kernel
private theorem evidence_88_16_52 :
    TeamC44CutCheck.reflects values 88 (degrees 88) 16 52 (88+16-52) (evidence 88 16 52)=true := by decide +kernel
private theorem row_88_cut_16 : checksCut values 88 (degrees 88) 16 evidence=true := by
  apply TeamC44RowCoverage.checksCut_of_exceptions values 88 (degrees 88) 16 evidence [44, 45, 46, 47, 48, 49, 50, 51, 52] (by decide +kernel)
  intro a member
  have cases : a=44 ∨ a=45 ∨ a=46 ∨ a=47 ∨ a=48 ∨ a=49 ∨ a=50 ∨ a=51 ∨ a=52 := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using member
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact evidence_88_16_44
  · exact evidence_88_16_45
  · exact evidence_88_16_46
  · exact evidence_88_16_47
  · exact evidence_88_16_48
  · exact evidence_88_16_49
  · exact evidence_88_16_50
  · exact evidence_88_16_51
  · exact evidence_88_16_52
private theorem evidence_88_17_44 :
    TeamC44CutCheck.reflects values 88 (degrees 88) 17 44 (88+17-44) (evidence 88 17 44)=true := by decide +kernel
private theorem evidence_88_17_45 :
    TeamC44CutCheck.reflects values 88 (degrees 88) 17 45 (88+17-45) (evidence 88 17 45)=true := by decide +kernel
private theorem evidence_88_17_46 :
    TeamC44CutCheck.reflects values 88 (degrees 88) 17 46 (88+17-46) (evidence 88 17 46)=true := by decide +kernel
private theorem evidence_88_17_47 :
    TeamC44CutCheck.reflects values 88 (degrees 88) 17 47 (88+17-47) (evidence 88 17 47)=true := by decide +kernel
private theorem evidence_88_17_48 :
    TeamC44CutCheck.reflects values 88 (degrees 88) 17 48 (88+17-48) (evidence 88 17 48)=true := by decide +kernel
private theorem evidence_88_17_49 :
    TeamC44CutCheck.reflects values 88 (degrees 88) 17 49 (88+17-49) (evidence 88 17 49)=true := by decide +kernel
private theorem evidence_88_17_50 :
    TeamC44CutCheck.reflects values 88 (degrees 88) 17 50 (88+17-50) (evidence 88 17 50)=true := by decide +kernel
private theorem evidence_88_17_51 :
    TeamC44CutCheck.reflects values 88 (degrees 88) 17 51 (88+17-51) (evidence 88 17 51)=true := by decide +kernel
private theorem evidence_88_17_52 :
    TeamC44CutCheck.reflects values 88 (degrees 88) 17 52 (88+17-52) (evidence 88 17 52)=true := by decide +kernel
private theorem row_88_cut_17 : checksCut values 88 (degrees 88) 17 evidence=true := by
  apply TeamC44RowCoverage.checksCut_of_exceptions values 88 (degrees 88) 17 evidence [44, 45, 46, 47, 48, 49, 50, 51, 52] (by decide +kernel)
  intro a member
  have cases : a=44 ∨ a=45 ∨ a=46 ∨ a=47 ∨ a=48 ∨ a=49 ∨ a=50 ∨ a=51 ∨ a=52 := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using member
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact evidence_88_17_44
  · exact evidence_88_17_45
  · exact evidence_88_17_46
  · exact evidence_88_17_47
  · exact evidence_88_17_48
  · exact evidence_88_17_49
  · exact evidence_88_17_50
  · exact evidence_88_17_51
  · exact evidence_88_17_52

private theorem row_88_cuts :
    (List.range (links 88)).all (fun t=>checksCut values 88 (degrees 88) t evidence)=true := by
  apply List.all_eq_true.mpr
  intro t present
  have bound := List.mem_range.mp present
  have exactLinks : links 88=18 := by decide
  rw [exactLinks] at bound
  have options : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 ∨ t=12 ∨ t=13 ∨ t=14 ∨ t=15 ∨ t=16 ∨ t=17 := by omega
  rcases options with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row_88_cut_0
  · exact row_88_cut_1
  · exact row_88_cut_2
  · exact row_88_cut_3
  · exact row_88_cut_4
  · exact row_88_cut_5
  · exact row_88_cut_6
  · exact row_88_cut_7
  · exact row_88_cut_8
  · exact row_88_cut_9
  · exact row_88_cut_10
  · exact row_88_cut_11
  · exact row_88_cut_12
  · exact row_88_cut_13
  · exact row_88_cut_14
  · exact row_88_cut_15
  · exact row_88_cut_16
  · exact row_88_cut_17

theorem row_88 : row 22 values degrees links thresholds widths evidence 88=true := by
  unfold row
  rw [ite_eq_right (by decide),ite_eq_right (by decide),ite_eq_right (by decide),row_88_cuts]
  decide +kernel


end Erdos556External.TeamC44Data
