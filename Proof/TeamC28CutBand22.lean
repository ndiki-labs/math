module
import all TeamC28CutRows

namespace Erdos556External.TeamC28CutBand22
open TeamC28CutRows
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_88 : row 88 = true := by decide +kernel
private theorem row_89 : row 89 = true := by decide +kernel
private theorem row_90 : row 90 = true := by decide +kernel
private theorem row_91 : row 91 = true := by decide +kernel

theorem at22 : FiniteBooleanRows.slice 110 4 row 22 = true := by
  apply List.all_eq_true.mpr
  intro j mem
  have below := List.mem_range.mp mem
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
  · change (if 88<110 then row 88 else true) = true
    rw [ite_eq_left (by decide : 88<110)]
    exact row_88
  · change (if 89<110 then row 89 else true) = true
    rw [ite_eq_left (by decide : 89<110)]
    exact row_89
  · change (if 90<110 then row 90 else true) = true
    rw [ite_eq_left (by decide : 90<110)]
    exact row_90
  · change (if 91<110 then row 91 else true) = true
    rw [ite_eq_left (by decide : 91<110)]
    exact row_91

private theorem row_92 : row 92 = true := by decide +kernel
private theorem row_93 : row 93 = true := by decide +kernel
private theorem row_94 : row 94 = true := by decide +kernel
private theorem row_95 : row 95 = true := by decide +kernel

theorem at23 : FiniteBooleanRows.slice 110 4 row 23 = true := by
  apply List.all_eq_true.mpr
  intro j mem
  have below := List.mem_range.mp mem
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
  · change (if 92<110 then row 92 else true) = true
    rw [ite_eq_left (by decide : 92<110)]
    exact row_92
  · change (if 93<110 then row 93 else true) = true
    rw [ite_eq_left (by decide : 93<110)]
    exact row_93
  · change (if 94<110 then row 94 else true) = true
    rw [ite_eq_left (by decide : 94<110)]
    exact row_94
  · change (if 95<110 then row 95 else true) = true
    rw [ite_eq_left (by decide : 95<110)]
    exact row_95

end Erdos556External.TeamC28CutBand22
