module
import all TeamC20CutRows

namespace Erdos556External.TeamC20CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good40 : TeamC20CutRows.row 40=true := by decide +kernel
private theorem good41 : TeamC20CutRows.row 41=true := by decide +kernel
private theorem good42 : TeamC20CutRows.row 42=true := by decide +kernel
private theorem good43 : TeamC20CutRows.row 43=true := by decide +kernel
private theorem good44 : TeamC20CutRows.row 44=true := by decide +kernel
private theorem good45 : TeamC20CutRows.row 45=true := by decide +kernel
private theorem good46 : TeamC20CutRows.row 46=true := by decide +kernel
theorem band40 (s : Nat) (lo : 40≤s) (hi : s<47) : TeamC20CutRows.row s=true := by
  have which : s=40 ∨ s=41 ∨ s=42 ∨ s=43 ∨ s=44 ∨ s=45 ∨ s=46 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact good40
  · exact good41
  · exact good42
  · exact good43
  · exact good44
  · exact good45
  · exact good46
end Erdos556External.TeamC20CutBands
