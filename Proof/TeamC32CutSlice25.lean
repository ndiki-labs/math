module
import all TeamC32CutRows

namespace Erdos556External.TeamC32CutData
open TeamC32CutRows
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_100 : row 100=true := by decide +kernel
private theorem row_101 : row 101=true := by decide +kernel
private theorem row_102 : row 102=true := by decide +kernel
private theorem row_103 : row 103=true := by decide +kernel

theorem slice_25 :
    ∀ j : Nat,j<4 → (if 4*25+j<126 then row (4*25+j) else true)=true := by
  intro j bound
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
  · rw [show 4*25+0=100 by rfl,ite_eq_left (by decide : 100<126)]
    exact row_100
  · rw [show 4*25+1=101 by rfl,ite_eq_left (by decide : 101<126)]
    exact row_101
  · rw [show 4*25+2=102 by rfl,ite_eq_left (by decide : 102<126)]
    exact row_102
  · rw [show 4*25+3=103 by rfl,ite_eq_left (by decide : 103<126)]
    exact row_103

end Erdos556External.TeamC32CutData
