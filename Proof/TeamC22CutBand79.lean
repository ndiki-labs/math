module
import all TeamC22CutRows

namespace Erdos556External.TeamC22CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good79 : TeamC22CutRows.row 79=true := by decide +kernel
private theorem good80 : TeamC22CutRows.row 80=true := by decide +kernel
private theorem good81 : TeamC22CutRows.row 81=true := by decide +kernel
private theorem good82 : TeamC22CutRows.row 82=true := by decide +kernel
private theorem good83 : TeamC22CutRows.row 83=true := by decide +kernel
private theorem good84 : TeamC22CutRows.row 84=true := by decide +kernel
private theorem good85 : TeamC22CutRows.row 85=true := by decide +kernel
theorem band79 (s : Nat) (lo : 79≤s) (hi : s<86) : TeamC22CutRows.row s=true := by
  have which : s=79 ∨ s=80 ∨ s=81 ∨ s=82 ∨ s=83 ∨ s=84 ∨ s=85 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact good79
  · exact good80
  · exact good81
  · exact good82
  · exact good83
  · exact good84
  · exact good85
end Erdos556External.TeamC22CutBands
