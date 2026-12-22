module
import all TeamC20CutRows

namespace Erdos556External.TeamC20CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good68 : TeamC20CutRows.row 68=true := by decide +kernel
private theorem good69 : TeamC20CutRows.row 69=true := by decide +kernel
private theorem good70 : TeamC20CutRows.row 70=true := by decide +kernel
private theorem good71 : TeamC20CutRows.row 71=true := by decide +kernel
private theorem good72 : TeamC20CutRows.row 72=true := by decide +kernel
private theorem good73 : TeamC20CutRows.row 73=true := by decide +kernel
private theorem good74 : TeamC20CutRows.row 74=true := by decide +kernel
theorem band68 (s : Nat) (lo : 68≤s) (hi : s<75) : TeamC20CutRows.row s=true := by
  have which : s=68 ∨ s=69 ∨ s=70 ∨ s=71 ∨ s=72 ∨ s=73 ∨ s=74 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact good68
  · exact good69
  · exact good70
  · exact good71
  · exact good72
  · exact good73
  · exact good74
end Erdos556External.TeamC20CutBands
