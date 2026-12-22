module
import all TeamC42RowCoverage
import all TeamC42Tables

namespace Erdos556External.TeamC42Data

open TeamC42Rows TeamC42Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_85_cut_0 : checksCut values 85 (degrees 85) 0 evidence=true := by decide +kernel
private theorem row_85_cut_1 : checksCut values 85 (degrees 85) 1 evidence=true := by decide +kernel
private theorem row_85_cut_2 : checksCut values 85 (degrees 85) 2 evidence=true := by decide +kernel
private theorem row_85_cut_3 : checksCut values 85 (degrees 85) 3 evidence=true := by decide +kernel
private theorem row_85_cut_4 : checksCut values 85 (degrees 85) 4 evidence=true := by decide +kernel
private theorem row_85_cut_5 : checksCut values 85 (degrees 85) 5 evidence=true := by decide +kernel
private theorem row_85_cut_6 : checksCut values 85 (degrees 85) 6 evidence=true := by decide +kernel
private theorem row_85_cut_7 : checksCut values 85 (degrees 85) 7 evidence=true := by decide +kernel
private theorem row_85_cut_8 : checksCut values 85 (degrees 85) 8 evidence=true := by decide +kernel
private theorem row_85_cut_9 : checksCut values 85 (degrees 85) 9 evidence=true := by decide +kernel
private theorem row_85_cut_10 : checksCut values 85 (degrees 85) 10 evidence=true := by decide +kernel
private theorem row_85_cut_11 : checksCut values 85 (degrees 85) 11 evidence=true := by decide +kernel
private theorem row_85_cut_12 : checksCut values 85 (degrees 85) 12 evidence=true := by decide +kernel
private theorem evidence_85_13_43 :
    TeamC42CutCheck.reflects values 85 (degrees 85) 13 43 (85+13-43) (evidence 85 13 43)=true := by decide +kernel
private theorem row_85_cut_13 : checksCut values 85 (degrees 85) 13 evidence=true := by
  apply TeamC42RowCoverage.checksCut_of_exceptions values 85 (degrees 85) 13 evidence [43] (by decide +kernel)
  intro a member
  have cases : a=43 := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using member
  rcases cases with rfl
  · exact evidence_85_13_43
private theorem evidence_85_14_43 :
    TeamC42CutCheck.reflects values 85 (degrees 85) 14 43 (85+14-43) (evidence 85 14 43)=true := by decide +kernel
private theorem evidence_85_14_44 :
    TeamC42CutCheck.reflects values 85 (degrees 85) 14 44 (85+14-44) (evidence 85 14 44)=true := by decide +kernel
private theorem evidence_85_14_45 :
    TeamC42CutCheck.reflects values 85 (degrees 85) 14 45 (85+14-45) (evidence 85 14 45)=true := by decide +kernel
private theorem row_85_cut_14 : checksCut values 85 (degrees 85) 14 evidence=true := by
  apply TeamC42RowCoverage.checksCut_of_exceptions values 85 (degrees 85) 14 evidence [43, 44, 45] (by decide +kernel)
  intro a member
  have cases : a=43 ∨ a=44 ∨ a=45 := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using member
  rcases cases with rfl|rfl|rfl
  · exact evidence_85_14_43
  · exact evidence_85_14_44
  · exact evidence_85_14_45
private theorem evidence_85_15_43 :
    TeamC42CutCheck.reflects values 85 (degrees 85) 15 43 (85+15-43) (evidence 85 15 43)=true := by decide +kernel
private theorem evidence_85_15_44 :
    TeamC42CutCheck.reflects values 85 (degrees 85) 15 44 (85+15-44) (evidence 85 15 44)=true := by decide +kernel
private theorem evidence_85_15_45 :
    TeamC42CutCheck.reflects values 85 (degrees 85) 15 45 (85+15-45) (evidence 85 15 45)=true := by decide +kernel
private theorem evidence_85_15_46 :
    TeamC42CutCheck.reflects values 85 (degrees 85) 15 46 (85+15-46) (evidence 85 15 46)=true := by decide +kernel
private theorem row_85_cut_15 : checksCut values 85 (degrees 85) 15 evidence=true := by
  apply TeamC42RowCoverage.checksCut_of_exceptions values 85 (degrees 85) 15 evidence [43, 44, 45, 46] (by decide +kernel)
  intro a member
  have cases : a=43 ∨ a=44 ∨ a=45 ∨ a=46 := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using member
  rcases cases with rfl|rfl|rfl|rfl
  · exact evidence_85_15_43
  · exact evidence_85_15_44
  · exact evidence_85_15_45
  · exact evidence_85_15_46
private theorem evidence_85_16_43 :
    TeamC42CutCheck.reflects values 85 (degrees 85) 16 43 (85+16-43) (evidence 85 16 43)=true := by decide +kernel
private theorem evidence_85_16_44 :
    TeamC42CutCheck.reflects values 85 (degrees 85) 16 44 (85+16-44) (evidence 85 16 44)=true := by decide +kernel
private theorem evidence_85_16_45 :
    TeamC42CutCheck.reflects values 85 (degrees 85) 16 45 (85+16-45) (evidence 85 16 45)=true := by decide +kernel
private theorem evidence_85_16_46 :
    TeamC42CutCheck.reflects values 85 (degrees 85) 16 46 (85+16-46) (evidence 85 16 46)=true := by decide +kernel
private theorem evidence_85_16_47 :
    TeamC42CutCheck.reflects values 85 (degrees 85) 16 47 (85+16-47) (evidence 85 16 47)=true := by decide +kernel
private theorem evidence_85_16_48 :
    TeamC42CutCheck.reflects values 85 (degrees 85) 16 48 (85+16-48) (evidence 85 16 48)=true := by decide +kernel
private theorem evidence_85_16_49 :
    TeamC42CutCheck.reflects values 85 (degrees 85) 16 49 (85+16-49) (evidence 85 16 49)=true := by decide +kernel
private theorem row_85_cut_16 : checksCut values 85 (degrees 85) 16 evidence=true := by
  apply TeamC42RowCoverage.checksCut_of_exceptions values 85 (degrees 85) 16 evidence [43, 44, 45, 46, 47, 48, 49] (by decide +kernel)
  intro a member
  have cases : a=43 ∨ a=44 ∨ a=45 ∨ a=46 ∨ a=47 ∨ a=48 ∨ a=49 := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using member
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact evidence_85_16_43
  · exact evidence_85_16_44
  · exact evidence_85_16_45
  · exact evidence_85_16_46
  · exact evidence_85_16_47
  · exact evidence_85_16_48
  · exact evidence_85_16_49
private theorem evidence_85_17_43 :
    TeamC42CutCheck.reflects values 85 (degrees 85) 17 43 (85+17-43) (evidence 85 17 43)=true := by decide +kernel
private theorem evidence_85_17_44 :
    TeamC42CutCheck.reflects values 85 (degrees 85) 17 44 (85+17-44) (evidence 85 17 44)=true := by decide +kernel
private theorem evidence_85_17_45 :
    TeamC42CutCheck.reflects values 85 (degrees 85) 17 45 (85+17-45) (evidence 85 17 45)=true := by decide +kernel
private theorem evidence_85_17_46 :
    TeamC42CutCheck.reflects values 85 (degrees 85) 17 46 (85+17-46) (evidence 85 17 46)=true := by decide +kernel
private theorem evidence_85_17_47 :
    TeamC42CutCheck.reflects values 85 (degrees 85) 17 47 (85+17-47) (evidence 85 17 47)=true := by decide +kernel
private theorem evidence_85_17_48 :
    TeamC42CutCheck.reflects values 85 (degrees 85) 17 48 (85+17-48) (evidence 85 17 48)=true := by decide +kernel
private theorem evidence_85_17_49 :
    TeamC42CutCheck.reflects values 85 (degrees 85) 17 49 (85+17-49) (evidence 85 17 49)=true := by decide +kernel
private theorem evidence_85_17_50 :
    TeamC42CutCheck.reflects values 85 (degrees 85) 17 50 (85+17-50) (evidence 85 17 50)=true := by decide +kernel
private theorem evidence_85_17_51 :
    TeamC42CutCheck.reflects values 85 (degrees 85) 17 51 (85+17-51) (evidence 85 17 51)=true := by decide +kernel
private theorem row_85_cut_17 : checksCut values 85 (degrees 85) 17 evidence=true := by
  apply TeamC42RowCoverage.checksCut_of_exceptions values 85 (degrees 85) 17 evidence [43, 44, 45, 46, 47, 48, 49, 50, 51] (by decide +kernel)
  intro a member
  have cases : a=43 ∨ a=44 ∨ a=45 ∨ a=46 ∨ a=47 ∨ a=48 ∨ a=49 ∨ a=50 ∨ a=51 := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using member
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact evidence_85_17_43
  · exact evidence_85_17_44
  · exact evidence_85_17_45
  · exact evidence_85_17_46
  · exact evidence_85_17_47
  · exact evidence_85_17_48
  · exact evidence_85_17_49
  · exact evidence_85_17_50
  · exact evidence_85_17_51

private theorem row_85_cuts :
    (List.range (links 85)).all (fun t=>checksCut values 85 (degrees 85) t evidence)=true := by
  apply List.all_eq_true.mpr
  intro t present
  have bound := List.mem_range.mp present
  have exactLinks : links 85=18 := by decide
  rw [exactLinks] at bound
  have options : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 ∨ t=12 ∨ t=13 ∨ t=14 ∨ t=15 ∨ t=16 ∨ t=17 := by omega
  rcases options with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row_85_cut_0
  · exact row_85_cut_1
  · exact row_85_cut_2
  · exact row_85_cut_3
  · exact row_85_cut_4
  · exact row_85_cut_5
  · exact row_85_cut_6
  · exact row_85_cut_7
  · exact row_85_cut_8
  · exact row_85_cut_9
  · exact row_85_cut_10
  · exact row_85_cut_11
  · exact row_85_cut_12
  · exact row_85_cut_13
  · exact row_85_cut_14
  · exact row_85_cut_15
  · exact row_85_cut_16
  · exact row_85_cut_17

theorem row_85 : row 21 values degrees links thresholds widths evidence 85=true := by
  unfold row
  rw [ite_eq_right (by decide),ite_eq_right (by decide),ite_eq_right (by decide),row_85_cuts]
  decide +kernel


end Erdos556External.TeamC42Data
