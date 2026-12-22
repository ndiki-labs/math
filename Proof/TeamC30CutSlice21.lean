module
import all TeamC30CutRows

namespace Erdos556External.TeamC30CutData
open TeamC30CutRows
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_84 : row 84=true := by decide +kernel
private theorem row_85 : row 85=true := by decide +kernel
private theorem row_86 : row 86=true := by decide +kernel
private theorem row_87 : row 87=true := by decide +kernel

theorem slice_21 :
    ∀ j : Nat,j<4 → (if 4*21+j<118 then row (4*21+j) else true)=true := by
  intro j bound
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
  · rw [show 4*21+0=84 by rfl,ite_eq_left (by decide : 84<118)]
    exact row_84
  · rw [show 4*21+1=85 by rfl,ite_eq_left (by decide : 85<118)]
    exact row_85
  · rw [show 4*21+2=86 by rfl,ite_eq_left (by decide : 86<118)]
    exact row_86
  · rw [show 4*21+3=87 by rfl,ite_eq_left (by decide : 87<118)]
    exact row_87

end Erdos556External.TeamC30CutData
