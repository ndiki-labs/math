module
import all TeamC24CutRows

namespace Erdos556External.TeamC24CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good90 : TeamC24CutRows.row 90 = true := by decide +kernel
private theorem good91 : TeamC24CutRows.row 91 = true := by decide +kernel
private theorem good92 : TeamC24CutRows.row 92 = true := by decide +kernel
private theorem good93 : TeamC24CutRows.row 93 = true := by decide +kernel
theorem band90 (s : Nat) (lo : 90≤s) (hi : s<94) : TeamC24CutRows.row s=true := by
  have which : s=90 ∨ s=91 ∨ s=92 ∨ s=93 := by omega
  rcases which with rfl|rfl|rfl|rfl
  · exact good90
  · exact good91
  · exact good92
  · exact good93
end Erdos556External.TeamC24CutBands
