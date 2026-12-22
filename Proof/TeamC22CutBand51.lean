module
import all TeamC22CutRows

namespace Erdos556External.TeamC22CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good51 : TeamC22CutRows.row 51=true := by decide +kernel
private theorem good52 : TeamC22CutRows.row 52=true := by decide +kernel
private theorem good53 : TeamC22CutRows.row 53=true := by decide +kernel
private theorem good54 : TeamC22CutRows.row 54=true := by decide +kernel
private theorem good55 : TeamC22CutRows.row 55=true := by decide +kernel
private theorem good56 : TeamC22CutRows.row 56=true := by decide +kernel
private theorem good57 : TeamC22CutRows.row 57=true := by decide +kernel
theorem band51 (s : Nat) (lo : 51≤s) (hi : s<58) : TeamC22CutRows.row s=true := by
  have which : s=51 ∨ s=52 ∨ s=53 ∨ s=54 ∨ s=55 ∨ s=56 ∨ s=57 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact good51
  · exact good52
  · exact good53
  · exact good54
  · exact good55
  · exact good56
  · exact good57
end Erdos556External.TeamC22CutBands
