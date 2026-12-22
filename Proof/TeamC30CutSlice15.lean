module
import all TeamC30CutRows

namespace Erdos556External.TeamC30CutData
open TeamC30CutRows
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_60 : row 60=true := by decide +kernel
private theorem row_61 : row 61=true := by decide +kernel
private theorem row_62 : row 62=true := by decide +kernel
private theorem row_63 : row 63=true := by decide +kernel

theorem slice_15 :
    ∀ j : Nat,j<4 → (if 4*15+j<118 then row (4*15+j) else true)=true := by
  intro j bound
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
  · rw [show 4*15+0=60 by rfl,ite_eq_left (by decide : 60<118)]
    exact row_60
  · rw [show 4*15+1=61 by rfl,ite_eq_left (by decide : 61<118)]
    exact row_61
  · rw [show 4*15+2=62 by rfl,ite_eq_left (by decide : 62<118)]
    exact row_62
  · rw [show 4*15+3=63 by rfl,ite_eq_left (by decide : 63<118)]
    exact row_63

end Erdos556External.TeamC30CutData
