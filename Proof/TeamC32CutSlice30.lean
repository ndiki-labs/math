module
import all TeamC32CutRows

namespace Erdos556External.TeamC32CutData
open TeamC32CutRows
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_120 : row 120=true := by decide +kernel
private theorem row_121 : row 121=true := by decide +kernel
private theorem row_122 : row 122=true := by decide +kernel
private theorem row_123 : row 123=true := by decide +kernel

theorem slice_30 :
    ∀ j : Nat,j<4 → (if 4*30+j<126 then row (4*30+j) else true)=true := by
  intro j bound
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
  · rw [show 4*30+0=120 by rfl,ite_eq_left (by decide : 120<126)]
    exact row_120
  · rw [show 4*30+1=121 by rfl,ite_eq_left (by decide : 121<126)]
    exact row_121
  · rw [show 4*30+2=122 by rfl,ite_eq_left (by decide : 122<126)]
    exact row_122
  · rw [show 4*30+3=123 by rfl,ite_eq_left (by decide : 123<126)]
    exact row_123

end Erdos556External.TeamC32CutData
