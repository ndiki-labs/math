module
import all TeamC24CutRows

namespace Erdos556External.TeamC24CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good55 : TeamC24CutRows.row 55 = true := by decide +kernel
private theorem good56 : TeamC24CutRows.row 56 = true := by decide +kernel
private theorem good57 : TeamC24CutRows.row 57 = true := by decide +kernel
private theorem good58 : TeamC24CutRows.row 58 = true := by decide +kernel
private theorem good59 : TeamC24CutRows.row 59 = true := by decide +kernel
private theorem good60 : TeamC24CutRows.row 60 = true := by decide +kernel
private theorem good61 : TeamC24CutRows.row 61 = true := by decide +kernel
theorem band55 (s : Nat) (lo : 55≤s) (hi : s<62) : TeamC24CutRows.row s=true := by
  have which : s=55 ∨ s=56 ∨ s=57 ∨ s=58 ∨ s=59 ∨ s=60 ∨ s=61 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact good55
  · exact good56
  · exact good57
  · exact good58
  · exact good59
  · exact good60
  · exact good61
end Erdos556External.TeamC24CutBands
