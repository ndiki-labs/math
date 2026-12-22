module
import all TeamC30CutRows

namespace Erdos556External.TeamC30CutData
open TeamC30CutRows
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_88 : row 88=true := by decide +kernel
private theorem row_89 : row 89=true := by decide +kernel
private theorem row_90 : row 90=true := by decide +kernel
private theorem row_91 : row 91=true := by decide +kernel

theorem slice_22 :
    ∀ j : Nat,j<4 → (if 4*22+j<118 then row (4*22+j) else true)=true := by
  intro j bound
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
  · rw [show 4*22+0=88 by rfl,ite_eq_left (by decide : 88<118)]
    exact row_88
  · rw [show 4*22+1=89 by rfl,ite_eq_left (by decide : 89<118)]
    exact row_89
  · rw [show 4*22+2=90 by rfl,ite_eq_left (by decide : 90<118)]
    exact row_90
  · rw [show 4*22+3=91 by rfl,ite_eq_left (by decide : 91<118)]
    exact row_91

end Erdos556External.TeamC30CutData
