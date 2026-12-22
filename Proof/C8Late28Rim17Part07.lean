module
import all C8LateProfileBase

namespace Erdos556External.C8LateProfiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem p28_17_3_3 : sliceOK 28 17 [3, 3] 3=true := by decide +kernel

private theorem p28_17_3_4 : sliceOK 28 17 [3, 4] 4=true := by decide +kernel

private theorem p28_17_3_5 : sliceOK 28 17 [3, 5] 5=true := by decide +kernel

private theorem p28_17_3_6 : sliceOK 28 17 [3, 6] 6=true := by decide +kernel

private theorem p28_17_3_7 : sliceOK 28 17 [3, 7] 7=true := by decide +kernel

theorem p28_17_3 : sliceOK 28 17 [3] 3=true := by
  apply split_slice [3] 3 (by decide)
  intro a lo hi
  change 3≤a at lo
  change a≤7 at hi
  have allowed : a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p28_17_3_3
  · exact p28_17_3_4
  · exact p28_17_3_5
  · exact p28_17_3_6
  · exact p28_17_3_7

theorem p28_17_4 : sliceOK 28 17 [4] 4=true := by decide +kernel

theorem p28_17_5 : sliceOK 28 17 [5] 5=true := by decide +kernel

theorem p28_17_6 : sliceOK 28 17 [6] 6=true := by decide +kernel

theorem p28_17_7 : sliceOK 28 17 [7] 7=true := by decide +kernel

end Erdos556External.C8LateProfiles
