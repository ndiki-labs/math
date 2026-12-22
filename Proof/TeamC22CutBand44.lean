module
import all TeamC22CutRows

namespace Erdos556External.TeamC22CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good44 : TeamC22CutRows.row 44=true := by decide +kernel
private theorem good45 : TeamC22CutRows.row 45=true := by decide +kernel
private theorem good46 : TeamC22CutRows.row 46=true := by decide +kernel
private theorem good47 : TeamC22CutRows.row 47=true := by decide +kernel
private theorem good48 : TeamC22CutRows.row 48=true := by decide +kernel
private theorem good49 : TeamC22CutRows.row 49=true := by decide +kernel
private theorem good50 : TeamC22CutRows.row 50=true := by decide +kernel
theorem band44 (s : Nat) (lo : 44≤s) (hi : s<51) : TeamC22CutRows.row s=true := by
  have which : s=44 ∨ s=45 ∨ s=46 ∨ s=47 ∨ s=48 ∨ s=49 ∨ s=50 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact good44
  · exact good45
  · exact good46
  · exact good47
  · exact good48
  · exact good49
  · exact good50
end Erdos556External.TeamC22CutBands
