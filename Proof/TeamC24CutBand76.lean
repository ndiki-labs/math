module
import all TeamC24CutRows

namespace Erdos556External.TeamC24CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good76 : TeamC24CutRows.row 76 = true := by decide +kernel
private theorem good77 : TeamC24CutRows.row 77 = true := by decide +kernel
private theorem good78 : TeamC24CutRows.row 78 = true := by decide +kernel
private theorem good79 : TeamC24CutRows.row 79 = true := by decide +kernel
private theorem good80 : TeamC24CutRows.row 80 = true := by decide +kernel
private theorem good81 : TeamC24CutRows.row 81 = true := by decide +kernel
private theorem good82 : TeamC24CutRows.row 82 = true := by decide +kernel
theorem band76 (s : Nat) (lo : 76≤s) (hi : s<83) : TeamC24CutRows.row s=true := by
  have which : s=76 ∨ s=77 ∨ s=78 ∨ s=79 ∨ s=80 ∨ s=81 ∨ s=82 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact good76
  · exact good77
  · exact good78
  · exact good79
  · exact good80
  · exact good81
  · exact good82
end Erdos556External.TeamC24CutBands
