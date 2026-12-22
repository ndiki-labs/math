module
import all TeamC28CutRows

namespace Erdos556External.TeamC28CutBand20
open TeamC28CutRows
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_80 : row 80 = true := by decide +kernel
private theorem row_81 : row 81 = true := by decide +kernel
private theorem row_82 : row 82 = true := by decide +kernel
private theorem row_83 : row 83 = true := by decide +kernel

theorem at20 : FiniteBooleanRows.slice 110 4 row 20 = true := by
  apply List.all_eq_true.mpr
  intro j mem
  have below := List.mem_range.mp mem
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
  · change (if 80<110 then row 80 else true) = true
    rw [ite_eq_left (by decide : 80<110)]
    exact row_80
  · change (if 81<110 then row 81 else true) = true
    rw [ite_eq_left (by decide : 81<110)]
    exact row_81
  · change (if 82<110 then row 82 else true) = true
    rw [ite_eq_left (by decide : 82<110)]
    exact row_82
  · change (if 83<110 then row 83 else true) = true
    rw [ite_eq_left (by decide : 83<110)]
    exact row_83

private theorem row_84 : row 84 = true := by decide +kernel
private theorem row_85 : row 85 = true := by decide +kernel
private theorem row_86 : row 86 = true := by decide +kernel
private theorem row_87 : row 87 = true := by decide +kernel

theorem at21 : FiniteBooleanRows.slice 110 4 row 21 = true := by
  apply List.all_eq_true.mpr
  intro j mem
  have below := List.mem_range.mp mem
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
  · change (if 84<110 then row 84 else true) = true
    rw [ite_eq_left (by decide : 84<110)]
    exact row_84
  · change (if 85<110 then row 85 else true) = true
    rw [ite_eq_left (by decide : 85<110)]
    exact row_85
  · change (if 86<110 then row 86 else true) = true
    rw [ite_eq_left (by decide : 86<110)]
    exact row_86
  · change (if 87<110 then row 87 else true) = true
    rw [ite_eq_left (by decide : 87<110)]
    exact row_87

end Erdos556External.TeamC28CutBand20
