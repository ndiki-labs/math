module
import all TeamC20CutRows

namespace Erdos556External.TeamC20CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good47 : TeamC20CutRows.row 47=true := by decide +kernel
private theorem good48 : TeamC20CutRows.row 48=true := by decide +kernel
private theorem good49 : TeamC20CutRows.row 49=true := by decide +kernel
private theorem good50 : TeamC20CutRows.row 50=true := by decide +kernel
private theorem good51 : TeamC20CutRows.row 51=true := by decide +kernel
private theorem good52 : TeamC20CutRows.row 52=true := by decide +kernel
private theorem good53 : TeamC20CutRows.row 53=true := by decide +kernel
theorem band47 (s : Nat) (lo : 47≤s) (hi : s<54) : TeamC20CutRows.row s=true := by
  have which : s=47 ∨ s=48 ∨ s=49 ∨ s=50 ∨ s=51 ∨ s=52 ∨ s=53 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact good47
  · exact good48
  · exact good49
  · exact good50
  · exact good51
  · exact good52
  · exact good53
end Erdos556External.TeamC20CutBands
