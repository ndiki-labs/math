module
import all TeamC26CutRows

namespace Erdos556External.TeamC26CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good101 : TeamC26CutRows.row 101 = true := by decide +kernel
theorem band101 (s : Nat) (lo : 101≤s) (hi : s<102) : TeamC26CutRows.row s=true := by
  have which : s=101 := by omega
  rcases which with rfl
  · exact good101
end Erdos556External.TeamC26CutBands
