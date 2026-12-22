module
import all TeamC28CutRows

namespace Erdos556External.TeamC28CutBand26
open TeamC28CutRows
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_104 : row 104 = true := by decide +kernel
private theorem row_105 : row 105 = true := by decide +kernel
private theorem row_106 : row 106 = true := by decide +kernel
private theorem row_107 : row 107 = true := by decide +kernel

theorem at26 : FiniteBooleanRows.slice 110 4 row 26 = true := by
  apply List.all_eq_true.mpr
  intro j mem
  have below := List.mem_range.mp mem
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
  · change (if 104<110 then row 104 else true) = true
    rw [ite_eq_left (by decide : 104<110)]
    exact row_104
  · change (if 105<110 then row 105 else true) = true
    rw [ite_eq_left (by decide : 105<110)]
    exact row_105
  · change (if 106<110 then row 106 else true) = true
    rw [ite_eq_left (by decide : 106<110)]
    exact row_106
  · change (if 107<110 then row 107 else true) = true
    rw [ite_eq_left (by decide : 107<110)]
    exact row_107

private theorem row_108 : row 108 = true := by decide +kernel
private theorem row_109 : row 109 = true := by decide +kernel

theorem at27 : FiniteBooleanRows.slice 110 4 row 27 = true := by
  apply List.all_eq_true.mpr
  intro j mem
  have below := List.mem_range.mp mem
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
  · change (if 108<110 then row 108 else true) = true
    rw [ite_eq_left (by decide : 108<110)]
    exact row_108
  · change (if 109<110 then row 109 else true) = true
    rw [ite_eq_left (by decide : 109<110)]
    exact row_109
  · rfl
  · rfl

end Erdos556External.TeamC28CutBand26
