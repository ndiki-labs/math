module
import all TeamC44RowCoverage
import all TeamC44Tables

namespace Erdos556External.TeamC44Data

open TeamC44Rows TeamC44Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_89_cut_0 : checksCut values 89 (degrees 89) 0 evidence=true := by decide +kernel
private theorem row_89_cut_1 : checksCut values 89 (degrees 89) 1 evidence=true := by decide +kernel
private theorem row_89_cut_2 : checksCut values 89 (degrees 89) 2 evidence=true := by decide +kernel
private theorem row_89_cut_3 : checksCut values 89 (degrees 89) 3 evidence=true := by decide +kernel
private theorem row_89_cut_4 : checksCut values 89 (degrees 89) 4 evidence=true := by decide +kernel
private theorem row_89_cut_5 : checksCut values 89 (degrees 89) 5 evidence=true := by decide +kernel
private theorem row_89_cut_6 : checksCut values 89 (degrees 89) 6 evidence=true := by decide +kernel
private theorem row_89_cut_7 : checksCut values 89 (degrees 89) 7 evidence=true := by decide +kernel
private theorem row_89_cut_8 : checksCut values 89 (degrees 89) 8 evidence=true := by decide +kernel
private theorem row_89_cut_9 : checksCut values 89 (degrees 89) 9 evidence=true := by decide +kernel
private theorem row_89_cut_10 : checksCut values 89 (degrees 89) 10 evidence=true := by decide +kernel
private theorem row_89_cut_11 : checksCut values 89 (degrees 89) 11 evidence=true := by decide +kernel
private theorem row_89_cut_12 : checksCut values 89 (degrees 89) 12 evidence=true := by decide +kernel
private theorem evidence_89_13_45 :
    TeamC44CutCheck.reflects values 89 (degrees 89) 13 45 (89+13-45) (evidence 89 13 45)=true := by decide +kernel
private theorem row_89_cut_13 : checksCut values 89 (degrees 89) 13 evidence=true := by
  apply TeamC44RowCoverage.checksCut_of_exceptions values 89 (degrees 89) 13 evidence [45] (by decide +kernel)
  intro a member
  have cases : a=45 := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using member
  rcases cases with rfl
  · exact evidence_89_13_45
private theorem evidence_89_14_45 :
    TeamC44CutCheck.reflects values 89 (degrees 89) 14 45 (89+14-45) (evidence 89 14 45)=true := by decide +kernel
private theorem evidence_89_14_46 :
    TeamC44CutCheck.reflects values 89 (degrees 89) 14 46 (89+14-46) (evidence 89 14 46)=true := by decide +kernel
private theorem row_89_cut_14 : checksCut values 89 (degrees 89) 14 evidence=true := by
  apply TeamC44RowCoverage.checksCut_of_exceptions values 89 (degrees 89) 14 evidence [45, 46] (by decide +kernel)
  intro a member
  have cases : a=45 ∨ a=46 := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using member
  rcases cases with rfl|rfl
  · exact evidence_89_14_45
  · exact evidence_89_14_46
private theorem evidence_89_15_45 :
    TeamC44CutCheck.reflects values 89 (degrees 89) 15 45 (89+15-45) (evidence 89 15 45)=true := by decide +kernel
private theorem evidence_89_15_46 :
    TeamC44CutCheck.reflects values 89 (degrees 89) 15 46 (89+15-46) (evidence 89 15 46)=true := by decide +kernel
private theorem evidence_89_15_47 :
    TeamC44CutCheck.reflects values 89 (degrees 89) 15 47 (89+15-47) (evidence 89 15 47)=true := by decide +kernel
private theorem evidence_89_15_48 :
    TeamC44CutCheck.reflects values 89 (degrees 89) 15 48 (89+15-48) (evidence 89 15 48)=true := by decide +kernel
private theorem row_89_cut_15 : checksCut values 89 (degrees 89) 15 evidence=true := by
  apply TeamC44RowCoverage.checksCut_of_exceptions values 89 (degrees 89) 15 evidence [45, 46, 47, 48] (by decide +kernel)
  intro a member
  have cases : a=45 ∨ a=46 ∨ a=47 ∨ a=48 := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using member
  rcases cases with rfl|rfl|rfl|rfl
  · exact evidence_89_15_45
  · exact evidence_89_15_46
  · exact evidence_89_15_47
  · exact evidence_89_15_48
private theorem evidence_89_16_45 :
    TeamC44CutCheck.reflects values 89 (degrees 89) 16 45 (89+16-45) (evidence 89 16 45)=true := by decide +kernel
private theorem evidence_89_16_46 :
    TeamC44CutCheck.reflects values 89 (degrees 89) 16 46 (89+16-46) (evidence 89 16 46)=true := by decide +kernel
private theorem evidence_89_16_47 :
    TeamC44CutCheck.reflects values 89 (degrees 89) 16 47 (89+16-47) (evidence 89 16 47)=true := by decide +kernel
private theorem evidence_89_16_48 :
    TeamC44CutCheck.reflects values 89 (degrees 89) 16 48 (89+16-48) (evidence 89 16 48)=true := by decide +kernel
private theorem evidence_89_16_49 :
    TeamC44CutCheck.reflects values 89 (degrees 89) 16 49 (89+16-49) (evidence 89 16 49)=true := by decide +kernel
private theorem evidence_89_16_50 :
    TeamC44CutCheck.reflects values 89 (degrees 89) 16 50 (89+16-50) (evidence 89 16 50)=true := by decide +kernel
private theorem row_89_cut_16 : checksCut values 89 (degrees 89) 16 evidence=true := by
  apply TeamC44RowCoverage.checksCut_of_exceptions values 89 (degrees 89) 16 evidence [45, 46, 47, 48, 49, 50] (by decide +kernel)
  intro a member
  have cases : a=45 ∨ a=46 ∨ a=47 ∨ a=48 ∨ a=49 ∨ a=50 := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using member
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact evidence_89_16_45
  · exact evidence_89_16_46
  · exact evidence_89_16_47
  · exact evidence_89_16_48
  · exact evidence_89_16_49
  · exact evidence_89_16_50
private theorem evidence_89_17_45 :
    TeamC44CutCheck.reflects values 89 (degrees 89) 17 45 (89+17-45) (evidence 89 17 45)=true := by decide +kernel
private theorem evidence_89_17_46 :
    TeamC44CutCheck.reflects values 89 (degrees 89) 17 46 (89+17-46) (evidence 89 17 46)=true := by decide +kernel
private theorem evidence_89_17_47 :
    TeamC44CutCheck.reflects values 89 (degrees 89) 17 47 (89+17-47) (evidence 89 17 47)=true := by decide +kernel
private theorem evidence_89_17_48 :
    TeamC44CutCheck.reflects values 89 (degrees 89) 17 48 (89+17-48) (evidence 89 17 48)=true := by decide +kernel
private theorem evidence_89_17_49 :
    TeamC44CutCheck.reflects values 89 (degrees 89) 17 49 (89+17-49) (evidence 89 17 49)=true := by decide +kernel
private theorem evidence_89_17_50 :
    TeamC44CutCheck.reflects values 89 (degrees 89) 17 50 (89+17-50) (evidence 89 17 50)=true := by decide +kernel
private theorem evidence_89_17_51 :
    TeamC44CutCheck.reflects values 89 (degrees 89) 17 51 (89+17-51) (evidence 89 17 51)=true := by decide +kernel
private theorem evidence_89_17_52 :
    TeamC44CutCheck.reflects values 89 (degrees 89) 17 52 (89+17-52) (evidence 89 17 52)=true := by decide +kernel
private theorem evidence_89_17_53 :
    TeamC44CutCheck.reflects values 89 (degrees 89) 17 53 (89+17-53) (evidence 89 17 53)=true := by decide +kernel
private theorem row_89_cut_17 : checksCut values 89 (degrees 89) 17 evidence=true := by
  apply TeamC44RowCoverage.checksCut_of_exceptions values 89 (degrees 89) 17 evidence [45, 46, 47, 48, 49, 50, 51, 52, 53] (by decide +kernel)
  intro a member
  have cases : a=45 ∨ a=46 ∨ a=47 ∨ a=48 ∨ a=49 ∨ a=50 ∨ a=51 ∨ a=52 ∨ a=53 := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using member
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact evidence_89_17_45
  · exact evidence_89_17_46
  · exact evidence_89_17_47
  · exact evidence_89_17_48
  · exact evidence_89_17_49
  · exact evidence_89_17_50
  · exact evidence_89_17_51
  · exact evidence_89_17_52
  · exact evidence_89_17_53

private theorem row_89_cuts :
    (List.range (links 89)).all (fun t=>checksCut values 89 (degrees 89) t evidence)=true := by
  apply List.all_eq_true.mpr
  intro t present
  have bound := List.mem_range.mp present
  have exactLinks : links 89=18 := by decide
  rw [exactLinks] at bound
  have options : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 ∨ t=12 ∨ t=13 ∨ t=14 ∨ t=15 ∨ t=16 ∨ t=17 := by omega
  rcases options with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row_89_cut_0
  · exact row_89_cut_1
  · exact row_89_cut_2
  · exact row_89_cut_3
  · exact row_89_cut_4
  · exact row_89_cut_5
  · exact row_89_cut_6
  · exact row_89_cut_7
  · exact row_89_cut_8
  · exact row_89_cut_9
  · exact row_89_cut_10
  · exact row_89_cut_11
  · exact row_89_cut_12
  · exact row_89_cut_13
  · exact row_89_cut_14
  · exact row_89_cut_15
  · exact row_89_cut_16
  · exact row_89_cut_17

theorem row_89 : row 22 values degrees links thresholds widths evidence 89=true := by
  unfold row
  rw [ite_eq_right (by decide),ite_eq_right (by decide),ite_eq_right (by decide),row_89_cuts]
  decide +kernel


end Erdos556External.TeamC44Data
