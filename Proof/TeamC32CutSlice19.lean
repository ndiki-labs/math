module
import all TeamC32CutRows

namespace Erdos556External.TeamC32CutData
open TeamC32CutRows
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_76 : row 76=true := by decide +kernel
private theorem row_77 : row 77=true := by decide +kernel
private theorem row_78 : row 78=true := by decide +kernel
private theorem row_79 : row 79=true := by decide +kernel

theorem slice_19 :
    ∀ j : Nat,j<4 → (if 4*19+j<126 then row (4*19+j) else true)=true := by
  intro j bound
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
  · rw [show 4*19+0=76 by rfl,ite_eq_left (by decide : 76<126)]
    exact row_76
  · rw [show 4*19+1=77 by rfl,ite_eq_left (by decide : 77<126)]
    exact row_77
  · rw [show 4*19+2=78 by rfl,ite_eq_left (by decide : 78<126)]
    exact row_78
  · rw [show 4*19+3=79 by rfl,ite_eq_left (by decide : 79<126)]
    exact row_79

end Erdos556External.TeamC32CutData
