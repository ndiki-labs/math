module
import all TeamC30CutRows

namespace Erdos556External.TeamC30CutData
open TeamC30CutRows
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_112 : row 112=true := by decide +kernel
private theorem row_113 : row 113=true := by decide +kernel
private theorem row_114 : row 114=true := by decide +kernel
private theorem row_115 : row 115=true := by decide +kernel

theorem slice_28 :
    ∀ j : Nat,j<4 → (if 4*28+j<118 then row (4*28+j) else true)=true := by
  intro j bound
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
  · rw [show 4*28+0=112 by rfl,ite_eq_left (by decide : 112<118)]
    exact row_112
  · rw [show 4*28+1=113 by rfl,ite_eq_left (by decide : 113<118)]
    exact row_113
  · rw [show 4*28+2=114 by rfl,ite_eq_left (by decide : 114<118)]
    exact row_114
  · rw [show 4*28+3=115 by rfl,ite_eq_left (by decide : 115<118)]
    exact row_115

end Erdos556External.TeamC30CutData
