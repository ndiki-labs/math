module
import all TeamC20CutRows

namespace Erdos556External.TeamC20CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good75 : TeamC20CutRows.row 75=true := by decide +kernel
private theorem good76 : TeamC20CutRows.row 76=true := by decide +kernel
private theorem good77 : TeamC20CutRows.row 77=true := by decide +kernel
theorem band75 (s : Nat) (lo : 75≤s) (hi : s<78) : TeamC20CutRows.row s=true := by
  have which : s=75 ∨ s=76 ∨ s=77 := by omega
  rcases which with rfl|rfl|rfl
  · exact good75
  · exact good76
  · exact good77
end Erdos556External.TeamC20CutBands
