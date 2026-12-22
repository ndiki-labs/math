module
import all TeamC24CutRows

namespace Erdos556External.TeamC24CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good62 : TeamC24CutRows.row 62 = true := by decide +kernel
private theorem good63 : TeamC24CutRows.row 63 = true := by decide +kernel
private theorem good64 : TeamC24CutRows.row 64 = true := by decide +kernel
private theorem good65 : TeamC24CutRows.row 65 = true := by decide +kernel
private theorem good66 : TeamC24CutRows.row 66 = true := by decide +kernel
private theorem good67 : TeamC24CutRows.row 67 = true := by decide +kernel
private theorem good68 : TeamC24CutRows.row 68 = true := by decide +kernel
theorem band62 (s : Nat) (lo : 62≤s) (hi : s<69) : TeamC24CutRows.row s=true := by
  have which : s=62 ∨ s=63 ∨ s=64 ∨ s=65 ∨ s=66 ∨ s=67 ∨ s=68 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact good62
  · exact good63
  · exact good64
  · exact good65
  · exact good66
  · exact good67
  · exact good68
end Erdos556External.TeamC24CutBands
