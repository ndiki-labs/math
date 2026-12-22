module
import all TeamC32CutRows

namespace Erdos556External.TeamC32CutData
open TeamC32CutRows
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_124 : row 124=true := by decide +kernel
private theorem row_125 : row 125=true := by decide +kernel

theorem slice_31 :
    ∀ j : Nat,j<4 → (if 4*31+j<126 then row (4*31+j) else true)=true := by
  intro j bound
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
  · rw [show 4*31+0=124 by rfl,ite_eq_left (by decide : 124<126)]
    exact row_124
  · rw [show 4*31+1=125 by rfl,ite_eq_left (by decide : 125<126)]
    exact row_125
  · rw [show 4*31+2=126 by rfl,ite_eq_right (by decide : ¬126<126)]
  · rw [show 4*31+3=127 by rfl,ite_eq_right (by decide : ¬127<126)]

end Erdos556External.TeamC32CutData
