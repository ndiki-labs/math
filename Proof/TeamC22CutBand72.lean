module
import all TeamC22CutRows

namespace Erdos556External.TeamC22CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good72 : TeamC22CutRows.row 72=true := by decide +kernel
private theorem good73 : TeamC22CutRows.row 73=true := by decide +kernel
private theorem good74 : TeamC22CutRows.row 74=true := by decide +kernel
private theorem good75 : TeamC22CutRows.row 75=true := by decide +kernel
private theorem good76 : TeamC22CutRows.row 76=true := by decide +kernel
private theorem good77 : TeamC22CutRows.row 77=true := by decide +kernel
private theorem good78 : TeamC22CutRows.row 78=true := by decide +kernel
theorem band72 (s : Nat) (lo : 72≤s) (hi : s<79) : TeamC22CutRows.row s=true := by
  have which : s=72 ∨ s=73 ∨ s=74 ∨ s=75 ∨ s=76 ∨ s=77 ∨ s=78 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact good72
  · exact good73
  · exact good74
  · exact good75
  · exact good76
  · exact good77
  · exact good78
end Erdos556External.TeamC22CutBands
