module
import all TeamC30CutRows

namespace Erdos556External.TeamC30CutData
open TeamC30CutRows
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_68 : row 68=true := by decide +kernel
private theorem row_69 : row 69=true := by decide +kernel
private theorem row_70 : row 70=true := by decide +kernel
private theorem row_71 : row 71=true := by decide +kernel

theorem slice_17 :
    ∀ j : Nat,j<4 → (if 4*17+j<118 then row (4*17+j) else true)=true := by
  intro j bound
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
  · rw [show 4*17+0=68 by rfl,ite_eq_left (by decide : 68<118)]
    exact row_68
  · rw [show 4*17+1=69 by rfl,ite_eq_left (by decide : 69<118)]
    exact row_69
  · rw [show 4*17+2=70 by rfl,ite_eq_left (by decide : 70<118)]
    exact row_70
  · rw [show 4*17+3=71 by rfl,ite_eq_left (by decide : 71<118)]
    exact row_71

end Erdos556External.TeamC30CutData
