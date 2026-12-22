module
import all TeamC32CutRows

namespace Erdos556External.TeamC32CutData
open TeamC32CutRows
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_80 : row 80=true := by decide +kernel
private theorem row_81 : row 81=true := by decide +kernel
private theorem row_82 : row 82=true := by decide +kernel
private theorem row_83 : row 83=true := by decide +kernel

theorem slice_20 :
    ∀ j : Nat,j<4 → (if 4*20+j<126 then row (4*20+j) else true)=true := by
  intro j bound
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
  · rw [show 4*20+0=80 by rfl,ite_eq_left (by decide : 80<126)]
    exact row_80
  · rw [show 4*20+1=81 by rfl,ite_eq_left (by decide : 81<126)]
    exact row_81
  · rw [show 4*20+2=82 by rfl,ite_eq_left (by decide : 82<126)]
    exact row_82
  · rw [show 4*20+3=83 by rfl,ite_eq_left (by decide : 83<126)]
    exact row_83

end Erdos556External.TeamC32CutData
