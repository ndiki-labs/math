module
import all TeamC26CutRows

namespace Erdos556External.TeamC26CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good73 : TeamC26CutRows.row 73 = true := by decide +kernel
private theorem good74 : TeamC26CutRows.row 74 = true := by decide +kernel
private theorem good75 : TeamC26CutRows.row 75 = true := by decide +kernel
private theorem good76 : TeamC26CutRows.row 76 = true := by decide +kernel
private theorem good77 : TeamC26CutRows.row 77 = true := by decide +kernel
private theorem good78 : TeamC26CutRows.row 78 = true := by decide +kernel
private theorem good79 : TeamC26CutRows.row 79 = true := by decide +kernel
theorem band73 (s : Nat) (lo : 73≤s) (hi : s<80) : TeamC26CutRows.row s=true := by
  have which : s=73 ∨ s=74 ∨ s=75 ∨ s=76 ∨ s=77 ∨ s=78 ∨ s=79 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact good73
  · exact good74
  · exact good75
  · exact good76
  · exact good77
  · exact good78
  · exact good79
end Erdos556External.TeamC26CutBands
