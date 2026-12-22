module
import all TeamC32CutRows

namespace Erdos556External.TeamC32CutData
open TeamC32CutRows
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_108 : row 108=true := by decide +kernel
private theorem row_109 : row 109=true := by decide +kernel
private theorem row_110 : row 110=true := by decide +kernel
private theorem row_111 : row 111=true := by decide +kernel

theorem slice_27 :
    ∀ j : Nat,j<4 → (if 4*27+j<126 then row (4*27+j) else true)=true := by
  intro j bound
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
  · rw [show 4*27+0=108 by rfl,ite_eq_left (by decide : 108<126)]
    exact row_108
  · rw [show 4*27+1=109 by rfl,ite_eq_left (by decide : 109<126)]
    exact row_109
  · rw [show 4*27+2=110 by rfl,ite_eq_left (by decide : 110<126)]
    exact row_110
  · rw [show 4*27+3=111 by rfl,ite_eq_left (by decide : 111<126)]
    exact row_111

end Erdos556External.TeamC32CutData
