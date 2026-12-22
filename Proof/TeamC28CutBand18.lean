module
import all TeamC28CutRows

namespace Erdos556External.TeamC28CutBand18
open TeamC28CutRows
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_72 : row 72 = true := by decide +kernel
private theorem row_73 : row 73 = true := by decide +kernel
private theorem row_74 : row 74 = true := by decide +kernel
private theorem row_75 : row 75 = true := by decide +kernel

theorem at18 : FiniteBooleanRows.slice 110 4 row 18 = true := by
  apply List.all_eq_true.mpr
  intro j mem
  have below := List.mem_range.mp mem
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
  · change (if 72<110 then row 72 else true) = true
    rw [ite_eq_left (by decide : 72<110)]
    exact row_72
  · change (if 73<110 then row 73 else true) = true
    rw [ite_eq_left (by decide : 73<110)]
    exact row_73
  · change (if 74<110 then row 74 else true) = true
    rw [ite_eq_left (by decide : 74<110)]
    exact row_74
  · change (if 75<110 then row 75 else true) = true
    rw [ite_eq_left (by decide : 75<110)]
    exact row_75

private theorem row_76 : row 76 = true := by decide +kernel
private theorem row_77 : row 77 = true := by decide +kernel
private theorem row_78 : row 78 = true := by decide +kernel
private theorem row_79 : row 79 = true := by decide +kernel

theorem at19 : FiniteBooleanRows.slice 110 4 row 19 = true := by
  apply List.all_eq_true.mpr
  intro j mem
  have below := List.mem_range.mp mem
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
  · change (if 76<110 then row 76 else true) = true
    rw [ite_eq_left (by decide : 76<110)]
    exact row_76
  · change (if 77<110 then row 77 else true) = true
    rw [ite_eq_left (by decide : 77<110)]
    exact row_77
  · change (if 78<110 then row 78 else true) = true
    rw [ite_eq_left (by decide : 78<110)]
    exact row_78
  · change (if 79<110 then row 79 else true) = true
    rw [ite_eq_left (by decide : 79<110)]
    exact row_79

end Erdos556External.TeamC28CutBand18
