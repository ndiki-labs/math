module
import all TeamC32CutRows

namespace Erdos556External.TeamC32CutData
open TeamC32CutRows
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_104 : row 104=true := by decide +kernel
private theorem row_105 : row 105=true := by decide +kernel
private theorem row_106 : row 106=true := by decide +kernel
private theorem row_107 : row 107=true := by decide +kernel

theorem slice_26 :
    ∀ j : Nat,j<4 → (if 4*26+j<126 then row (4*26+j) else true)=true := by
  intro j bound
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
  · rw [show 4*26+0=104 by rfl,ite_eq_left (by decide : 104<126)]
    exact row_104
  · rw [show 4*26+1=105 by rfl,ite_eq_left (by decide : 105<126)]
    exact row_105
  · rw [show 4*26+2=106 by rfl,ite_eq_left (by decide : 106<126)]
    exact row_106
  · rw [show 4*26+3=107 by rfl,ite_eq_left (by decide : 107<126)]
    exact row_107

end Erdos556External.TeamC32CutData
