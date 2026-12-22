module
import all TeamC26CutRows

namespace Erdos556External.TeamC26CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good59 : TeamC26CutRows.row 59 = true := by decide +kernel
private theorem good60 : TeamC26CutRows.row 60 = true := by decide +kernel
private theorem good61 : TeamC26CutRows.row 61 = true := by decide +kernel
private theorem good62 : TeamC26CutRows.row 62 = true := by decide +kernel
private theorem good63 : TeamC26CutRows.row 63 = true := by decide +kernel
private theorem good64 : TeamC26CutRows.row 64 = true := by decide +kernel
private theorem good65 : TeamC26CutRows.row 65 = true := by decide +kernel
theorem band59 (s : Nat) (lo : 59≤s) (hi : s<66) : TeamC26CutRows.row s=true := by
  have which : s=59 ∨ s=60 ∨ s=61 ∨ s=62 ∨ s=63 ∨ s=64 ∨ s=65 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact good59
  · exact good60
  · exact good61
  · exact good62
  · exact good63
  · exact good64
  · exact good65
end Erdos556External.TeamC26CutBands
