module
import all TeamC26CutRows

namespace Erdos556External.TeamC26CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good87 : TeamC26CutRows.row 87 = true := by decide +kernel
private theorem good88 : TeamC26CutRows.row 88 = true := by decide +kernel
private theorem good89 : TeamC26CutRows.row 89 = true := by decide +kernel
private theorem good90 : TeamC26CutRows.row 90 = true := by decide +kernel
private theorem good91 : TeamC26CutRows.row 91 = true := by decide +kernel
private theorem good92 : TeamC26CutRows.row 92 = true := by decide +kernel
private theorem good93 : TeamC26CutRows.row 93 = true := by decide +kernel
theorem band87 (s : Nat) (lo : 87≤s) (hi : s<94) : TeamC26CutRows.row s=true := by
  have which : s=87 ∨ s=88 ∨ s=89 ∨ s=90 ∨ s=91 ∨ s=92 ∨ s=93 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact good87
  · exact good88
  · exact good89
  · exact good90
  · exact good91
  · exact good92
  · exact good93
end Erdos556External.TeamC26CutBands
