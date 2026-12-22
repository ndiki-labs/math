module
import all TeamC26CutRows

namespace Erdos556External.TeamC26CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good80 : TeamC26CutRows.row 80 = true := by decide +kernel
private theorem good81 : TeamC26CutRows.row 81 = true := by decide +kernel
private theorem good82 : TeamC26CutRows.row 82 = true := by decide +kernel
private theorem good83 : TeamC26CutRows.row 83 = true := by decide +kernel
private theorem good84 : TeamC26CutRows.row 84 = true := by decide +kernel
private theorem good85 : TeamC26CutRows.row 85 = true := by decide +kernel
private theorem good86 : TeamC26CutRows.row 86 = true := by decide +kernel
theorem band80 (s : Nat) (lo : 80≤s) (hi : s<87) : TeamC26CutRows.row s=true := by
  have which : s=80 ∨ s=81 ∨ s=82 ∨ s=83 ∨ s=84 ∨ s=85 ∨ s=86 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact good80
  · exact good81
  · exact good82
  · exact good83
  · exact good84
  · exact good85
  · exact good86
end Erdos556External.TeamC26CutBands
