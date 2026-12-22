module
import all Odd28LateRows

namespace Erdos556External.Odd28TailRows
open Odd28LateRows FiniteBooleanRows
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def tailCell (i : Nat) : Bool :=
  let s := 112+4+i
  if needsCredit 28 s then true else row 28 s (links s-1) false

theorem early (j : Nat) (lo : j<22) : slice 110 4 tailCell j=true := by
  unfold slice
  apply List.all_eq_true.mpr
  intro k mem
  have small:=List.mem_range.mp mem
  rw [ite_eq_left (by omega : 4*j+k<110)]
  exact ite_eq_left (show needsCredit 28 (116+(4*j+k)) by
    unfold needsCredit creditHigh
    omega)

end Erdos556External.Odd28TailRows
