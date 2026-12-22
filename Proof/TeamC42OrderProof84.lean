module
import all TeamC42RowCoverage
import all TeamC42Tables

namespace Erdos556External.TeamC42Data

open TeamC42Rows TeamC42Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_84_cut_0 : checksCut values 84 (degrees 84) 0 evidence=true := by decide +kernel
private theorem row_84_cut_1 : checksCut values 84 (degrees 84) 1 evidence=true := by decide +kernel
private theorem row_84_cut_2 : checksCut values 84 (degrees 84) 2 evidence=true := by decide +kernel
private theorem row_84_cut_3 : checksCut values 84 (degrees 84) 3 evidence=true := by decide +kernel
private theorem row_84_cut_4 : checksCut values 84 (degrees 84) 4 evidence=true := by decide +kernel
private theorem row_84_cut_5 : checksCut values 84 (degrees 84) 5 evidence=true := by decide +kernel
private theorem row_84_cut_6 : checksCut values 84 (degrees 84) 6 evidence=true := by decide +kernel
private theorem row_84_cut_7 : checksCut values 84 (degrees 84) 7 evidence=true := by decide +kernel
private theorem row_84_cut_8 : checksCut values 84 (degrees 84) 8 evidence=true := by decide +kernel
private theorem row_84_cut_9 : checksCut values 84 (degrees 84) 9 evidence=true := by decide +kernel
private theorem row_84_cut_10 : checksCut values 84 (degrees 84) 10 evidence=true := by decide +kernel
private theorem row_84_cut_11 : checksCut values 84 (degrees 84) 11 evidence=true := by decide +kernel
private theorem evidence_84_12_43 :
    TeamC42CutCheck.reflects values 84 (degrees 84) 12 43 (84+12-43) (evidence 84 12 43)=true := by decide +kernel
private theorem evidence_84_12_44 :
    TeamC42CutCheck.reflects values 84 (degrees 84) 12 44 (84+12-44) (evidence 84 12 44)=true := by decide +kernel
private theorem row_84_cut_12 : checksCut values 84 (degrees 84) 12 evidence=true := by
  apply TeamC42RowCoverage.checksCut_of_exceptions values 84 (degrees 84) 12 evidence [43, 44] (by decide +kernel)
  intro a member
  have cases : a=43 ∨ a=44 := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using member
  rcases cases with rfl|rfl
  · exact evidence_84_12_43
  · exact evidence_84_12_44
private theorem evidence_84_13_43 :
    TeamC42CutCheck.reflects values 84 (degrees 84) 13 43 (84+13-43) (evidence 84 13 43)=true := by decide +kernel
private theorem evidence_84_13_44 :
    TeamC42CutCheck.reflects values 84 (degrees 84) 13 44 (84+13-44) (evidence 84 13 44)=true := by decide +kernel
private theorem evidence_84_13_45 :
    TeamC42CutCheck.reflects values 84 (degrees 84) 13 45 (84+13-45) (evidence 84 13 45)=true := by decide +kernel
private theorem row_84_cut_13 : checksCut values 84 (degrees 84) 13 evidence=true := by
  apply TeamC42RowCoverage.checksCut_of_exceptions values 84 (degrees 84) 13 evidence [43, 44, 45] (by decide +kernel)
  intro a member
  have cases : a=43 ∨ a=44 ∨ a=45 := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using member
  rcases cases with rfl|rfl|rfl
  · exact evidence_84_13_43
  · exact evidence_84_13_44
  · exact evidence_84_13_45
private theorem evidence_84_14_43 :
    TeamC42CutCheck.reflects values 84 (degrees 84) 14 43 (84+14-43) (evidence 84 14 43)=true := by decide +kernel
private theorem evidence_84_14_44 :
    TeamC42CutCheck.reflects values 84 (degrees 84) 14 44 (84+14-44) (evidence 84 14 44)=true := by decide +kernel
private theorem evidence_84_14_45 :
    TeamC42CutCheck.reflects values 84 (degrees 84) 14 45 (84+14-45) (evidence 84 14 45)=true := by decide +kernel
private theorem evidence_84_14_46 :
    TeamC42CutCheck.reflects values 84 (degrees 84) 14 46 (84+14-46) (evidence 84 14 46)=true := by decide +kernel
private theorem evidence_84_14_47 :
    TeamC42CutCheck.reflects values 84 (degrees 84) 14 47 (84+14-47) (evidence 84 14 47)=true := by decide +kernel
private theorem evidence_84_14_48 :
    TeamC42CutCheck.reflects values 84 (degrees 84) 14 48 (84+14-48) (evidence 84 14 48)=true := by decide +kernel
private theorem evidence_84_14_49 :
    TeamC42CutCheck.reflects values 84 (degrees 84) 14 49 (84+14-49) (evidence 84 14 49)=true := by decide +kernel
private theorem row_84_cut_14 : checksCut values 84 (degrees 84) 14 evidence=true := by
  apply TeamC42RowCoverage.checksCut_of_exceptions values 84 (degrees 84) 14 evidence [43, 44, 45, 46, 47, 48, 49] (by decide +kernel)
  intro a member
  have cases : a=43 ∨ a=44 ∨ a=45 ∨ a=46 ∨ a=47 ∨ a=48 ∨ a=49 := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using member
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact evidence_84_14_43
  · exact evidence_84_14_44
  · exact evidence_84_14_45
  · exact evidence_84_14_46
  · exact evidence_84_14_47
  · exact evidence_84_14_48
  · exact evidence_84_14_49
private theorem evidence_84_15_42 :
    TeamC42CutCheck.reflects values 84 (degrees 84) 15 42 (84+15-42) (evidence 84 15 42)=true := by decide +kernel
private theorem evidence_84_15_43 :
    TeamC42CutCheck.reflects values 84 (degrees 84) 15 43 (84+15-43) (evidence 84 15 43)=true := by decide +kernel
private theorem evidence_84_15_44 :
    TeamC42CutCheck.reflects values 84 (degrees 84) 15 44 (84+15-44) (evidence 84 15 44)=true := by decide +kernel
private theorem evidence_84_15_45 :
    TeamC42CutCheck.reflects values 84 (degrees 84) 15 45 (84+15-45) (evidence 84 15 45)=true := by decide +kernel
private theorem evidence_84_15_46 :
    TeamC42CutCheck.reflects values 84 (degrees 84) 15 46 (84+15-46) (evidence 84 15 46)=true := by decide +kernel
private theorem evidence_84_15_47 :
    TeamC42CutCheck.reflects values 84 (degrees 84) 15 47 (84+15-47) (evidence 84 15 47)=true := by decide +kernel
private theorem evidence_84_15_48 :
    TeamC42CutCheck.reflects values 84 (degrees 84) 15 48 (84+15-48) (evidence 84 15 48)=true := by decide +kernel
private theorem evidence_84_15_49 :
    TeamC42CutCheck.reflects values 84 (degrees 84) 15 49 (84+15-49) (evidence 84 15 49)=true := by decide +kernel
private theorem row_84_cut_15 : checksCut values 84 (degrees 84) 15 evidence=true := by
  apply TeamC42RowCoverage.checksCut_of_exceptions values 84 (degrees 84) 15 evidence [42, 43, 44, 45, 46, 47, 48, 49] (by decide +kernel)
  intro a member
  have cases : a=42 ∨ a=43 ∨ a=44 ∨ a=45 ∨ a=46 ∨ a=47 ∨ a=48 ∨ a=49 := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using member
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact evidence_84_15_42
  · exact evidence_84_15_43
  · exact evidence_84_15_44
  · exact evidence_84_15_45
  · exact evidence_84_15_46
  · exact evidence_84_15_47
  · exact evidence_84_15_48
  · exact evidence_84_15_49
private theorem evidence_84_16_42 :
    TeamC42CutCheck.reflects values 84 (degrees 84) 16 42 (84+16-42) (evidence 84 16 42)=true := by decide +kernel
private theorem evidence_84_16_43 :
    TeamC42CutCheck.reflects values 84 (degrees 84) 16 43 (84+16-43) (evidence 84 16 43)=true := by decide +kernel
private theorem evidence_84_16_44 :
    TeamC42CutCheck.reflects values 84 (degrees 84) 16 44 (84+16-44) (evidence 84 16 44)=true := by decide +kernel
private theorem evidence_84_16_45 :
    TeamC42CutCheck.reflects values 84 (degrees 84) 16 45 (84+16-45) (evidence 84 16 45)=true := by decide +kernel
private theorem evidence_84_16_46 :
    TeamC42CutCheck.reflects values 84 (degrees 84) 16 46 (84+16-46) (evidence 84 16 46)=true := by decide +kernel
private theorem evidence_84_16_47 :
    TeamC42CutCheck.reflects values 84 (degrees 84) 16 47 (84+16-47) (evidence 84 16 47)=true := by decide +kernel
private theorem evidence_84_16_48 :
    TeamC42CutCheck.reflects values 84 (degrees 84) 16 48 (84+16-48) (evidence 84 16 48)=true := by decide +kernel
private theorem evidence_84_16_49 :
    TeamC42CutCheck.reflects values 84 (degrees 84) 16 49 (84+16-49) (evidence 84 16 49)=true := by decide +kernel
private theorem evidence_84_16_50 :
    TeamC42CutCheck.reflects values 84 (degrees 84) 16 50 (84+16-50) (evidence 84 16 50)=true := by decide +kernel
private theorem row_84_cut_16 : checksCut values 84 (degrees 84) 16 evidence=true := by
  apply TeamC42RowCoverage.checksCut_of_exceptions values 84 (degrees 84) 16 evidence [42, 43, 44, 45, 46, 47, 48, 49, 50] (by decide +kernel)
  intro a member
  have cases : a=42 ∨ a=43 ∨ a=44 ∨ a=45 ∨ a=46 ∨ a=47 ∨ a=48 ∨ a=49 ∨ a=50 := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using member
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact evidence_84_16_42
  · exact evidence_84_16_43
  · exact evidence_84_16_44
  · exact evidence_84_16_45
  · exact evidence_84_16_46
  · exact evidence_84_16_47
  · exact evidence_84_16_48
  · exact evidence_84_16_49
  · exact evidence_84_16_50
private theorem evidence_84_17_42 :
    TeamC42CutCheck.reflects values 84 (degrees 84) 17 42 (84+17-42) (evidence 84 17 42)=true := by decide +kernel
private theorem evidence_84_17_43 :
    TeamC42CutCheck.reflects values 84 (degrees 84) 17 43 (84+17-43) (evidence 84 17 43)=true := by decide +kernel
private theorem evidence_84_17_44 :
    TeamC42CutCheck.reflects values 84 (degrees 84) 17 44 (84+17-44) (evidence 84 17 44)=true := by decide +kernel
private theorem evidence_84_17_45 :
    TeamC42CutCheck.reflects values 84 (degrees 84) 17 45 (84+17-45) (evidence 84 17 45)=true := by decide +kernel
private theorem evidence_84_17_46 :
    TeamC42CutCheck.reflects values 84 (degrees 84) 17 46 (84+17-46) (evidence 84 17 46)=true := by decide +kernel
private theorem evidence_84_17_47 :
    TeamC42CutCheck.reflects values 84 (degrees 84) 17 47 (84+17-47) (evidence 84 17 47)=true := by decide +kernel
private theorem evidence_84_17_48 :
    TeamC42CutCheck.reflects values 84 (degrees 84) 17 48 (84+17-48) (evidence 84 17 48)=true := by decide +kernel
private theorem evidence_84_17_49 :
    TeamC42CutCheck.reflects values 84 (degrees 84) 17 49 (84+17-49) (evidence 84 17 49)=true := by decide +kernel
private theorem evidence_84_17_50 :
    TeamC42CutCheck.reflects values 84 (degrees 84) 17 50 (84+17-50) (evidence 84 17 50)=true := by decide +kernel
private theorem row_84_cut_17 : checksCut values 84 (degrees 84) 17 evidence=true := by
  apply TeamC42RowCoverage.checksCut_of_exceptions values 84 (degrees 84) 17 evidence [42, 43, 44, 45, 46, 47, 48, 49, 50] (by decide +kernel)
  intro a member
  have cases : a=42 ∨ a=43 ∨ a=44 ∨ a=45 ∨ a=46 ∨ a=47 ∨ a=48 ∨ a=49 ∨ a=50 := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using member
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact evidence_84_17_42
  · exact evidence_84_17_43
  · exact evidence_84_17_44
  · exact evidence_84_17_45
  · exact evidence_84_17_46
  · exact evidence_84_17_47
  · exact evidence_84_17_48
  · exact evidence_84_17_49
  · exact evidence_84_17_50

private theorem row_84_cuts :
    (List.range (links 84)).all (fun t=>checksCut values 84 (degrees 84) t evidence)=true := by
  apply List.all_eq_true.mpr
  intro t present
  have bound := List.mem_range.mp present
  have exactLinks : links 84=18 := by decide
  rw [exactLinks] at bound
  have options : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 ∨ t=12 ∨ t=13 ∨ t=14 ∨ t=15 ∨ t=16 ∨ t=17 := by omega
  rcases options with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row_84_cut_0
  · exact row_84_cut_1
  · exact row_84_cut_2
  · exact row_84_cut_3
  · exact row_84_cut_4
  · exact row_84_cut_5
  · exact row_84_cut_6
  · exact row_84_cut_7
  · exact row_84_cut_8
  · exact row_84_cut_9
  · exact row_84_cut_10
  · exact row_84_cut_11
  · exact row_84_cut_12
  · exact row_84_cut_13
  · exact row_84_cut_14
  · exact row_84_cut_15
  · exact row_84_cut_16
  · exact row_84_cut_17

theorem row_84 : row 21 values degrees links thresholds widths evidence 84=true := by
  unfold row
  rw [ite_eq_right (by decide),ite_eq_right (by decide),ite_eq_right (by decide),row_84_cuts]
  decide +kernel


end Erdos556External.TeamC42Data
