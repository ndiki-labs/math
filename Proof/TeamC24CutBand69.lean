module
import all TeamC24CutRows

namespace Erdos556External.TeamC24CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good69 : TeamC24CutRows.row 69 = true := by decide +kernel
private theorem good70 : TeamC24CutRows.row 70 = true := by decide +kernel
private theorem good71 : TeamC24CutRows.row 71 = true := by decide +kernel
private theorem good72 : TeamC24CutRows.row 72 = true := by decide +kernel
private theorem good73 : TeamC24CutRows.row 73 = true := by decide +kernel
private theorem good74 : TeamC24CutRows.row 74 = true := by decide +kernel
private theorem good75 : TeamC24CutRows.row 75 = true := by decide +kernel
theorem band69 (s : Nat) (lo : 69≤s) (hi : s<76) : TeamC24CutRows.row s=true := by
  have which : s=69 ∨ s=70 ∨ s=71 ∨ s=72 ∨ s=73 ∨ s=74 ∨ s=75 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact good69
  · exact good70
  · exact good71
  · exact good72
  · exact good73
  · exact good74
  · exact good75
end Erdos556External.TeamC24CutBands
