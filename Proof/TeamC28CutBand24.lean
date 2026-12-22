module
import all TeamC28CutRows

namespace Erdos556External.TeamC28CutBand24
open TeamC28CutRows
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_96 : row 96 = true := by decide +kernel
private theorem row_97 : row 97 = true := by decide +kernel
private theorem row_98 : row 98 = true := by decide +kernel
private theorem row_99 : row 99 = true := by decide +kernel

theorem at24 : FiniteBooleanRows.slice 110 4 row 24 = true := by
  apply List.all_eq_true.mpr
  intro j mem
  have below := List.mem_range.mp mem
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
  · change (if 96<110 then row 96 else true) = true
    rw [ite_eq_left (by decide : 96<110)]
    exact row_96
  · change (if 97<110 then row 97 else true) = true
    rw [ite_eq_left (by decide : 97<110)]
    exact row_97
  · change (if 98<110 then row 98 else true) = true
    rw [ite_eq_left (by decide : 98<110)]
    exact row_98
  · change (if 99<110 then row 99 else true) = true
    rw [ite_eq_left (by decide : 99<110)]
    exact row_99

private theorem row_100 : row 100 = true := by decide +kernel
private theorem row_101 : row 101 = true := by decide +kernel
private theorem row_102 : row 102 = true := by decide +kernel
private theorem row_103 : row 103 = true := by decide +kernel

theorem at25 : FiniteBooleanRows.slice 110 4 row 25 = true := by
  apply List.all_eq_true.mpr
  intro j mem
  have below := List.mem_range.mp mem
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
  · change (if 100<110 then row 100 else true) = true
    rw [ite_eq_left (by decide : 100<110)]
    exact row_100
  · change (if 101<110 then row 101 else true) = true
    rw [ite_eq_left (by decide : 101<110)]
    exact row_101
  · change (if 102<110 then row 102 else true) = true
    rw [ite_eq_left (by decide : 102<110)]
    exact row_102
  · change (if 103<110 then row 103 else true) = true
    rw [ite_eq_left (by decide : 103<110)]
    exact row_103

end Erdos556External.TeamC28CutBand24
