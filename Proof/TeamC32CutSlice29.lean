module
import all TeamC32CutRows

namespace Erdos556External.TeamC32CutData
open TeamC32CutRows
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_116 : row 116=true := by decide +kernel
private theorem row_117 : row 117=true := by decide +kernel
private theorem row_118 : row 118=true := by decide +kernel
private theorem row_119 : row 119=true := by decide +kernel

theorem slice_29 :
    ∀ j : Nat,j<4 → (if 4*29+j<126 then row (4*29+j) else true)=true := by
  intro j bound
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
  · rw [show 4*29+0=116 by rfl,ite_eq_left (by decide : 116<126)]
    exact row_116
  · rw [show 4*29+1=117 by rfl,ite_eq_left (by decide : 117<126)]
    exact row_117
  · rw [show 4*29+2=118 by rfl,ite_eq_left (by decide : 118<126)]
    exact row_118
  · rw [show 4*29+3=119 by rfl,ite_eq_left (by decide : 119<126)]
    exact row_119

end Erdos556External.TeamC32CutData
