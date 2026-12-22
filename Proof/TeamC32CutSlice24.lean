module
import all TeamC32CutRows

namespace Erdos556External.TeamC32CutData
open TeamC32CutRows
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_96 : row 96=true := by decide +kernel
private theorem row_97 : row 97=true := by decide +kernel
private theorem row_98 : row 98=true := by decide +kernel
private theorem row_99 : row 99=true := by decide +kernel

theorem slice_24 :
    ∀ j : Nat,j<4 → (if 4*24+j<126 then row (4*24+j) else true)=true := by
  intro j bound
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
  · rw [show 4*24+0=96 by rfl,ite_eq_left (by decide : 96<126)]
    exact row_96
  · rw [show 4*24+1=97 by rfl,ite_eq_left (by decide : 97<126)]
    exact row_97
  · rw [show 4*24+2=98 by rfl,ite_eq_left (by decide : 98<126)]
    exact row_98
  · rw [show 4*24+3=99 by rfl,ite_eq_left (by decide : 99<126)]
    exact row_99

end Erdos556External.TeamC32CutData
