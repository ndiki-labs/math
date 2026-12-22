module
import all TeamC30CutRows

namespace Erdos556External.TeamC30CutData
open TeamC30CutRows
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem row_64 : row 64=true := by decide +kernel
private theorem row_65 : row 65=true := by decide +kernel
private theorem row_66 : row 66=true := by decide +kernel
private theorem row_67 : row 67=true := by decide +kernel

theorem slice_16 :
    ∀ j : Nat,j<4 → (if 4*16+j<118 then row (4*16+j) else true)=true := by
  intro j bound
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
  · rw [show 4*16+0=64 by rfl,ite_eq_left (by decide : 64<118)]
    exact row_64
  · rw [show 4*16+1=65 by rfl,ite_eq_left (by decide : 65<118)]
    exact row_65
  · rw [show 4*16+2=66 by rfl,ite_eq_left (by decide : 66<118)]
    exact row_66
  · rw [show 4*16+3=67 by rfl,ite_eq_left (by decide : 67<118)]
    exact row_67

end Erdos556External.TeamC30CutData
