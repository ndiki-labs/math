module
import all TeamC26CutRows

namespace Erdos556External.TeamC26CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good94 : TeamC26CutRows.row 94 = true := by decide +kernel
private theorem good95 : TeamC26CutRows.row 95 = true := by decide +kernel
private theorem good96 : TeamC26CutRows.row 96 = true := by decide +kernel
private theorem good97 : TeamC26CutRows.row 97 = true := by decide +kernel
private theorem good98 : TeamC26CutRows.row 98 = true := by decide +kernel
private theorem good99 : TeamC26CutRows.row 99 = true := by decide +kernel
private theorem good100 : TeamC26CutRows.row 100 = true := by decide +kernel
theorem band94 (s : Nat) (lo : 94≤s) (hi : s<101) : TeamC26CutRows.row s=true := by
  have which : s=94 ∨ s=95 ∨ s=96 ∨ s=97 ∨ s=98 ∨ s=99 ∨ s=100 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact good94
  · exact good95
  · exact good96
  · exact good97
  · exact good98
  · exact good99
  · exact good100
end Erdos556External.TeamC26CutBands
