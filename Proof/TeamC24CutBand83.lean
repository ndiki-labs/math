module
import all TeamC24CutRows

namespace Erdos556External.TeamC24CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good83 : TeamC24CutRows.row 83 = true := by decide +kernel
private theorem good84 : TeamC24CutRows.row 84 = true := by decide +kernel
private theorem good85 : TeamC24CutRows.row 85 = true := by decide +kernel
private theorem good86 : TeamC24CutRows.row 86 = true := by decide +kernel
private theorem good87 : TeamC24CutRows.row 87 = true := by decide +kernel
private theorem good88 : TeamC24CutRows.row 88 = true := by decide +kernel
private theorem good89 : TeamC24CutRows.row 89 = true := by decide +kernel
theorem band83 (s : Nat) (lo : 83≤s) (hi : s<90) : TeamC24CutRows.row s=true := by
  have which : s=83 ∨ s=84 ∨ s=85 ∨ s=86 ∨ s=87 ∨ s=88 ∨ s=89 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact good83
  · exact good84
  · exact good85
  · exact good86
  · exact good87
  · exact good88
  · exact good89
end Erdos556External.TeamC24CutBands
