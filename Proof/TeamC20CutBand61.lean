module
import all TeamC20CutRows

namespace Erdos556External.TeamC20CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good61 : TeamC20CutRows.row 61=true := by decide +kernel
private theorem good62 : TeamC20CutRows.row 62=true := by decide +kernel
private theorem good63 : TeamC20CutRows.row 63=true := by decide +kernel
private theorem good64 : TeamC20CutRows.row 64=true := by decide +kernel
private theorem good65 : TeamC20CutRows.row 65=true := by decide +kernel
private theorem good66 : TeamC20CutRows.row 66=true := by decide +kernel
private theorem good67 : TeamC20CutRows.row 67=true := by decide +kernel
theorem band61 (s : Nat) (lo : 61≤s) (hi : s<68) : TeamC20CutRows.row s=true := by
  have which : s=61 ∨ s=62 ∨ s=63 ∨ s=64 ∨ s=65 ∨ s=66 ∨ s=67 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact good61
  · exact good62
  · exact good63
  · exact good64
  · exact good65
  · exact good66
  · exact good67
end Erdos556External.TeamC20CutBands
