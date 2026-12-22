module
import all TeamC24CutRows

namespace Erdos556External.TeamC24CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good48 : TeamC24CutRows.row 48 = true := by decide +kernel
private theorem good49 : TeamC24CutRows.row 49 = true := by decide +kernel
private theorem good50 : TeamC24CutRows.row 50 = true := by decide +kernel
private theorem good51 : TeamC24CutRows.row 51 = true := by decide +kernel
private theorem good52 : TeamC24CutRows.row 52 = true := by decide +kernel
private theorem good53 : TeamC24CutRows.row 53 = true := by decide +kernel
private theorem good54 : TeamC24CutRows.row 54 = true := by decide +kernel
theorem band48 (s : Nat) (lo : 48≤s) (hi : s<55) : TeamC24CutRows.row s=true := by
  have which : s=48 ∨ s=49 ∨ s=50 ∨ s=51 ∨ s=52 ∨ s=53 ∨ s=54 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact good48
  · exact good49
  · exact good50
  · exact good51
  · exact good52
  · exact good53
  · exact good54
end Erdos556External.TeamC24CutBands
