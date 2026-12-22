module
import all TeamC26CutRows

namespace Erdos556External.TeamC26CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good66 : TeamC26CutRows.row 66 = true := by decide +kernel
private theorem good67 : TeamC26CutRows.row 67 = true := by decide +kernel
private theorem good68 : TeamC26CutRows.row 68 = true := by decide +kernel
private theorem good69 : TeamC26CutRows.row 69 = true := by decide +kernel
private theorem good70 : TeamC26CutRows.row 70 = true := by decide +kernel
private theorem good71 : TeamC26CutRows.row 71 = true := by decide +kernel
private theorem good72 : TeamC26CutRows.row 72 = true := by decide +kernel
theorem band66 (s : Nat) (lo : 66≤s) (hi : s<73) : TeamC26CutRows.row s=true := by
  have which : s=66 ∨ s=67 ∨ s=68 ∨ s=69 ∨ s=70 ∨ s=71 ∨ s=72 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact good66
  · exact good67
  · exact good68
  · exact good69
  · exact good70
  · exact good71
  · exact good72
end Erdos556External.TeamC26CutBands
