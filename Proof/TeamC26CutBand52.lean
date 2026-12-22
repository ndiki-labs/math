module
import all TeamC26CutRows

namespace Erdos556External.TeamC26CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good52 : TeamC26CutRows.row 52 = true := by decide +kernel
private theorem good53 : TeamC26CutRows.row 53 = true := by decide +kernel
private theorem good54 : TeamC26CutRows.row 54 = true := by decide +kernel
private theorem good55 : TeamC26CutRows.row 55 = true := by decide +kernel
private theorem good56 : TeamC26CutRows.row 56 = true := by decide +kernel
private theorem good57 : TeamC26CutRows.row 57 = true := by decide +kernel
private theorem good58 : TeamC26CutRows.row 58 = true := by decide +kernel
theorem band52 (s : Nat) (lo : 52≤s) (hi : s<59) : TeamC26CutRows.row s=true := by
  have which : s=52 ∨ s=53 ∨ s=54 ∨ s=55 ∨ s=56 ∨ s=57 ∨ s=58 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact good52
  · exact good53
  · exact good54
  · exact good55
  · exact good56
  · exact good57
  · exact good58
end Erdos556External.TeamC26CutBands
