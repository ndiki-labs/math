module
import all TeamC42RowCoverage
import all TeamC42Tables

namespace Erdos556External.TeamC42Data

open TeamC42Rows TeamC42Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_87_cut_0 : checksCut values 87 (degrees 87) 0 evidence=true := by decide +kernel
private theorem row_87_cut_1 : checksCut values 87 (degrees 87) 1 evidence=true := by decide +kernel
private theorem row_87_cut_2 : checksCut values 87 (degrees 87) 2 evidence=true := by decide +kernel
private theorem row_87_cut_3 : checksCut values 87 (degrees 87) 3 evidence=true := by decide +kernel
private theorem row_87_cut_4 : checksCut values 87 (degrees 87) 4 evidence=true := by decide +kernel
private theorem row_87_cut_5 : checksCut values 87 (degrees 87) 5 evidence=true := by decide +kernel
private theorem row_87_cut_6 : checksCut values 87 (degrees 87) 6 evidence=true := by decide +kernel
private theorem row_87_cut_7 : checksCut values 87 (degrees 87) 7 evidence=true := by decide +kernel
private theorem row_87_cut_8 : checksCut values 87 (degrees 87) 8 evidence=true := by decide +kernel
private theorem row_87_cut_9 : checksCut values 87 (degrees 87) 9 evidence=true := by decide +kernel
private theorem row_87_cut_10 : checksCut values 87 (degrees 87) 10 evidence=true := by decide +kernel
private theorem row_87_cut_11 : checksCut values 87 (degrees 87) 11 evidence=true := by decide +kernel
private theorem row_87_cut_12 : checksCut values 87 (degrees 87) 12 evidence=true := by decide +kernel
private theorem row_87_cut_13 : checksCut values 87 (degrees 87) 13 evidence=true := by decide +kernel
private theorem row_87_cut_14 : checksCut values 87 (degrees 87) 14 evidence=true := by decide +kernel
private theorem evidence_87_15_44 :
    TeamC42CutCheck.reflects values 87 (degrees 87) 15 44 (87+15-44) (evidence 87 15 44)=true := by decide +kernel
private theorem row_87_cut_15 : checksCut values 87 (degrees 87) 15 evidence=true := by
  apply TeamC42RowCoverage.checksCut_of_exceptions values 87 (degrees 87) 15 evidence [44] (by decide +kernel)
  intro a member
  have cases : a=44 := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using member
  rcases cases with rfl
  · exact evidence_87_15_44
private theorem evidence_87_16_44 :
    TeamC42CutCheck.reflects values 87 (degrees 87) 16 44 (87+16-44) (evidence 87 16 44)=true := by decide +kernel
private theorem evidence_87_16_45 :
    TeamC42CutCheck.reflects values 87 (degrees 87) 16 45 (87+16-45) (evidence 87 16 45)=true := by decide +kernel
private theorem row_87_cut_16 : checksCut values 87 (degrees 87) 16 evidence=true := by
  apply TeamC42RowCoverage.checksCut_of_exceptions values 87 (degrees 87) 16 evidence [44, 45] (by decide +kernel)
  intro a member
  have cases : a=44 ∨ a=45 := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using member
  rcases cases with rfl|rfl
  · exact evidence_87_16_44
  · exact evidence_87_16_45
private theorem evidence_87_17_44 :
    TeamC42CutCheck.reflects values 87 (degrees 87) 17 44 (87+17-44) (evidence 87 17 44)=true := by decide +kernel
private theorem evidence_87_17_45 :
    TeamC42CutCheck.reflects values 87 (degrees 87) 17 45 (87+17-45) (evidence 87 17 45)=true := by decide +kernel
private theorem evidence_87_17_46 :
    TeamC42CutCheck.reflects values 87 (degrees 87) 17 46 (87+17-46) (evidence 87 17 46)=true := by decide +kernel
private theorem row_87_cut_17 : checksCut values 87 (degrees 87) 17 evidence=true := by
  apply TeamC42RowCoverage.checksCut_of_exceptions values 87 (degrees 87) 17 evidence [44, 45, 46] (by decide +kernel)
  intro a member
  have cases : a=44 ∨ a=45 ∨ a=46 := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using member
  rcases cases with rfl|rfl|rfl
  · exact evidence_87_17_44
  · exact evidence_87_17_45
  · exact evidence_87_17_46

private theorem row_87_cuts :
    (List.range (links 87)).all (fun t=>checksCut values 87 (degrees 87) t evidence)=true := by
  apply List.all_eq_true.mpr
  intro t present
  have bound := List.mem_range.mp present
  have exactLinks : links 87=18 := by decide
  rw [exactLinks] at bound
  have options : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 ∨ t=12 ∨ t=13 ∨ t=14 ∨ t=15 ∨ t=16 ∨ t=17 := by omega
  rcases options with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row_87_cut_0
  · exact row_87_cut_1
  · exact row_87_cut_2
  · exact row_87_cut_3
  · exact row_87_cut_4
  · exact row_87_cut_5
  · exact row_87_cut_6
  · exact row_87_cut_7
  · exact row_87_cut_8
  · exact row_87_cut_9
  · exact row_87_cut_10
  · exact row_87_cut_11
  · exact row_87_cut_12
  · exact row_87_cut_13
  · exact row_87_cut_14
  · exact row_87_cut_15
  · exact row_87_cut_16
  · exact row_87_cut_17

theorem row_87 : row 21 values degrees links thresholds widths evidence 87=true := by
  unfold row
  rw [ite_eq_right (by decide),ite_eq_right (by decide),ite_eq_right (by decide),row_87_cuts]
  decide +kernel


end Erdos556External.TeamC42Data
