module
import all TeamC20CutRows

namespace Erdos556External.TeamC20CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good54 : TeamC20CutRows.row 54=true := by decide +kernel
private theorem good55 : TeamC20CutRows.row 55=true := by decide +kernel
private theorem good56 : TeamC20CutRows.row 56=true := by decide +kernel
private theorem good57 : TeamC20CutRows.row 57=true := by decide +kernel
private theorem good58 : TeamC20CutRows.row 58=true := by decide +kernel
private theorem good59 : TeamC20CutRows.row 59=true := by decide +kernel
private theorem good60 : TeamC20CutRows.row 60=true := by decide +kernel
theorem band54 (s : Nat) (lo : 54≤s) (hi : s<61) : TeamC20CutRows.row s=true := by
  have which : s=54 ∨ s=55 ∨ s=56 ∨ s=57 ∨ s=58 ∨ s=59 ∨ s=60 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact good54
  · exact good55
  · exact good56
  · exact good57
  · exact good58
  · exact good59
  · exact good60
end Erdos556External.TeamC20CutBands
