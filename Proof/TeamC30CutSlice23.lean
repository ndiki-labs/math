module
import all TeamC30CutRows

namespace Erdos556External.TeamC30CutData
open TeamC30CutRows
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_92 : row 92=true := by decide +kernel
private theorem row_93 : row 93=true := by decide +kernel
private theorem row_94 : row 94=true := by decide +kernel
private theorem row_95 : row 95=true := by decide +kernel

theorem slice_23 :
    ∀ j : Nat,j<4 → (if 4*23+j<118 then row (4*23+j) else true)=true := by
  intro j bound
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
  · rw [show 4*23+0=92 by rfl,ite_eq_left (by decide : 92<118)]
    exact row_92
  · rw [show 4*23+1=93 by rfl,ite_eq_left (by decide : 93<118)]
    exact row_93
  · rw [show 4*23+2=94 by rfl,ite_eq_left (by decide : 94<118)]
    exact row_94
  · rw [show 4*23+3=95 by rfl,ite_eq_left (by decide : 95<118)]
    exact row_95

end Erdos556External.TeamC30CutData
