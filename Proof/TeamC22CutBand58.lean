module
import all TeamC22CutRows

namespace Erdos556External.TeamC22CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good58 : TeamC22CutRows.row 58=true := by decide +kernel
private theorem good59 : TeamC22CutRows.row 59=true := by decide +kernel
private theorem good60 : TeamC22CutRows.row 60=true := by decide +kernel
private theorem good61 : TeamC22CutRows.row 61=true := by decide +kernel
private theorem good62 : TeamC22CutRows.row 62=true := by decide +kernel
private theorem good63 : TeamC22CutRows.row 63=true := by decide +kernel
private theorem good64 : TeamC22CutRows.row 64=true := by decide +kernel
theorem band58 (s : Nat) (lo : 58≤s) (hi : s<65) : TeamC22CutRows.row s=true := by
  have which : s=58 ∨ s=59 ∨ s=60 ∨ s=61 ∨ s=62 ∨ s=63 ∨ s=64 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact good58
  · exact good59
  · exact good60
  · exact good61
  · exact good62
  · exact good63
  · exact good64
end Erdos556External.TeamC22CutBands
