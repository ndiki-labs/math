module
import all TeamC22CutRows

namespace Erdos556External.TeamC22CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good65 : TeamC22CutRows.row 65=true := by decide +kernel
private theorem good66 : TeamC22CutRows.row 66=true := by decide +kernel
private theorem good67 : TeamC22CutRows.row 67=true := by decide +kernel
private theorem good68 : TeamC22CutRows.row 68=true := by decide +kernel
private theorem good69 : TeamC22CutRows.row 69=true := by decide +kernel
private theorem good70 : TeamC22CutRows.row 70=true := by decide +kernel
private theorem good71 : TeamC22CutRows.row 71=true := by decide +kernel
theorem band65 (s : Nat) (lo : 65≤s) (hi : s<72) : TeamC22CutRows.row s=true := by
  have which : s=65 ∨ s=66 ∨ s=67 ∨ s=68 ∨ s=69 ∨ s=70 ∨ s=71 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact good65
  · exact good66
  · exact good67
  · exact good68
  · exact good69
  · exact good70
  · exact good71
end Erdos556External.TeamC22CutBands
