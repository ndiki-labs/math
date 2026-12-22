module
import all TeamC42RowCoverage
import all TeamC42Tables

namespace Erdos556External.TeamC42Data

open TeamC42Rows TeamC42Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_86_cut_0 : checksCut values 86 (degrees 86) 0 evidence=true := by decide +kernel
private theorem row_86_cut_1 : checksCut values 86 (degrees 86) 1 evidence=true := by decide +kernel
private theorem row_86_cut_2 : checksCut values 86 (degrees 86) 2 evidence=true := by decide +kernel
private theorem row_86_cut_3 : checksCut values 86 (degrees 86) 3 evidence=true := by decide +kernel
private theorem row_86_cut_4 : checksCut values 86 (degrees 86) 4 evidence=true := by decide +kernel
private theorem row_86_cut_5 : checksCut values 86 (degrees 86) 5 evidence=true := by decide +kernel
private theorem row_86_cut_6 : checksCut values 86 (degrees 86) 6 evidence=true := by decide +kernel
private theorem row_86_cut_7 : checksCut values 86 (degrees 86) 7 evidence=true := by decide +kernel
private theorem row_86_cut_8 : checksCut values 86 (degrees 86) 8 evidence=true := by decide +kernel
private theorem row_86_cut_9 : checksCut values 86 (degrees 86) 9 evidence=true := by decide +kernel
private theorem row_86_cut_10 : checksCut values 86 (degrees 86) 10 evidence=true := by decide +kernel
private theorem row_86_cut_11 : checksCut values 86 (degrees 86) 11 evidence=true := by decide +kernel
private theorem row_86_cut_12 : checksCut values 86 (degrees 86) 12 evidence=true := by decide +kernel
private theorem row_86_cut_13 : checksCut values 86 (degrees 86) 13 evidence=true := by decide +kernel
private theorem row_86_cut_14 : checksCut values 86 (degrees 86) 14 evidence=true := by decide +kernel
private theorem evidence_86_15_43 :
    TeamC42CutCheck.reflects values 86 (degrees 86) 15 43 (86+15-43) (evidence 86 15 43)=true := by decide +kernel
private theorem evidence_86_15_44 :
    TeamC42CutCheck.reflects values 86 (degrees 86) 15 44 (86+15-44) (evidence 86 15 44)=true := by decide +kernel
private theorem evidence_86_15_45 :
    TeamC42CutCheck.reflects values 86 (degrees 86) 15 45 (86+15-45) (evidence 86 15 45)=true := by decide +kernel
private theorem row_86_cut_15 : checksCut values 86 (degrees 86) 15 evidence=true := by
  apply TeamC42RowCoverage.checksCut_of_exceptions values 86 (degrees 86) 15 evidence [43, 44, 45] (by decide +kernel)
  intro a member
  have cases : a=43 ∨ a=44 ∨ a=45 := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using member
  rcases cases with rfl|rfl|rfl
  · exact evidence_86_15_43
  · exact evidence_86_15_44
  · exact evidence_86_15_45
private theorem evidence_86_16_43 :
    TeamC42CutCheck.reflects values 86 (degrees 86) 16 43 (86+16-43) (evidence 86 16 43)=true := by decide +kernel
private theorem evidence_86_16_44 :
    TeamC42CutCheck.reflects values 86 (degrees 86) 16 44 (86+16-44) (evidence 86 16 44)=true := by decide +kernel
private theorem evidence_86_16_45 :
    TeamC42CutCheck.reflects values 86 (degrees 86) 16 45 (86+16-45) (evidence 86 16 45)=true := by decide +kernel
private theorem evidence_86_16_46 :
    TeamC42CutCheck.reflects values 86 (degrees 86) 16 46 (86+16-46) (evidence 86 16 46)=true := by decide +kernel
private theorem row_86_cut_16 : checksCut values 86 (degrees 86) 16 evidence=true := by
  apply TeamC42RowCoverage.checksCut_of_exceptions values 86 (degrees 86) 16 evidence [43, 44, 45, 46] (by decide +kernel)
  intro a member
  have cases : a=43 ∨ a=44 ∨ a=45 ∨ a=46 := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using member
  rcases cases with rfl|rfl|rfl|rfl
  · exact evidence_86_16_43
  · exact evidence_86_16_44
  · exact evidence_86_16_45
  · exact evidence_86_16_46
private theorem evidence_86_17_43 :
    TeamC42CutCheck.reflects values 86 (degrees 86) 17 43 (86+17-43) (evidence 86 17 43)=true := by decide +kernel
private theorem evidence_86_17_44 :
    TeamC42CutCheck.reflects values 86 (degrees 86) 17 44 (86+17-44) (evidence 86 17 44)=true := by decide +kernel
private theorem evidence_86_17_45 :
    TeamC42CutCheck.reflects values 86 (degrees 86) 17 45 (86+17-45) (evidence 86 17 45)=true := by decide +kernel
private theorem evidence_86_17_46 :
    TeamC42CutCheck.reflects values 86 (degrees 86) 17 46 (86+17-46) (evidence 86 17 46)=true := by decide +kernel
private theorem evidence_86_17_47 :
    TeamC42CutCheck.reflects values 86 (degrees 86) 17 47 (86+17-47) (evidence 86 17 47)=true := by decide +kernel
private theorem evidence_86_17_48 :
    TeamC42CutCheck.reflects values 86 (degrees 86) 17 48 (86+17-48) (evidence 86 17 48)=true := by decide +kernel
private theorem row_86_cut_17 : checksCut values 86 (degrees 86) 17 evidence=true := by
  apply TeamC42RowCoverage.checksCut_of_exceptions values 86 (degrees 86) 17 evidence [43, 44, 45, 46, 47, 48] (by decide +kernel)
  intro a member
  have cases : a=43 ∨ a=44 ∨ a=45 ∨ a=46 ∨ a=47 ∨ a=48 := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using member
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact evidence_86_17_43
  · exact evidence_86_17_44
  · exact evidence_86_17_45
  · exact evidence_86_17_46
  · exact evidence_86_17_47
  · exact evidence_86_17_48

private theorem row_86_cuts :
    (List.range (links 86)).all (fun t=>checksCut values 86 (degrees 86) t evidence)=true := by
  apply List.all_eq_true.mpr
  intro t present
  have bound := List.mem_range.mp present
  have exactLinks : links 86=18 := by decide
  rw [exactLinks] at bound
  have options : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 ∨ t=12 ∨ t=13 ∨ t=14 ∨ t=15 ∨ t=16 ∨ t=17 := by omega
  rcases options with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row_86_cut_0
  · exact row_86_cut_1
  · exact row_86_cut_2
  · exact row_86_cut_3
  · exact row_86_cut_4
  · exact row_86_cut_5
  · exact row_86_cut_6
  · exact row_86_cut_7
  · exact row_86_cut_8
  · exact row_86_cut_9
  · exact row_86_cut_10
  · exact row_86_cut_11
  · exact row_86_cut_12
  · exact row_86_cut_13
  · exact row_86_cut_14
  · exact row_86_cut_15
  · exact row_86_cut_16
  · exact row_86_cut_17

theorem row_86 : row 21 values degrees links thresholds widths evidence 86=true := by
  unfold row
  rw [ite_eq_right (by decide),ite_eq_right (by decide),ite_eq_right (by decide),row_86_cuts]
  decide +kernel


end Erdos556External.TeamC42Data
