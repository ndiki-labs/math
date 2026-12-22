module
import all TeamC30CutRows

namespace Erdos556External.TeamC30CutData
open TeamC30CutRows
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_72 : row 72=true := by decide +kernel
private theorem row_73 : row 73=true := by decide +kernel
private theorem row_74 : row 74=true := by decide +kernel
private theorem row_75 : row 75=true := by decide +kernel

theorem slice_18 :
    ∀ j : Nat,j<4 → (if 4*18+j<118 then row (4*18+j) else true)=true := by
  intro j bound
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
  · rw [show 4*18+0=72 by rfl,ite_eq_left (by decide : 72<118)]
    exact row_72
  · rw [show 4*18+1=73 by rfl,ite_eq_left (by decide : 73<118)]
    exact row_73
  · rw [show 4*18+2=74 by rfl,ite_eq_left (by decide : 74<118)]
    exact row_74
  · rw [show 4*18+3=75 by rfl,ite_eq_left (by decide : 75<118)]
    exact row_75

end Erdos556External.TeamC30CutData
