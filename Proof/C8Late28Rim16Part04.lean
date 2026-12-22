module
import all C8LateProfileBase

namespace Erdos556External.C8LateProfiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem p28_16_2_2_2 : sliceOK 28 16 [2, 2, 2] 2=true := by decide +kernel

private theorem p28_16_2_2_3 : sliceOK 28 16 [2, 2, 3] 3=true := by decide +kernel

private theorem p28_16_2_2_4 : sliceOK 28 16 [2, 2, 4] 4=true := by decide +kernel

private theorem p28_16_2_2_5 : sliceOK 28 16 [2, 2, 5] 5=true := by decide +kernel

private theorem p28_16_2_2_6 : sliceOK 28 16 [2, 2, 6] 6=true := by decide +kernel

private theorem p28_16_2_2 : sliceOK 28 16 [2, 2] 2=true := by
  apply split_slice [2, 2] 2 (by decide)
  intro a lo hi
  change 2≤a at lo
  change a≤6 at hi
  have allowed : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p28_16_2_2_2
  · exact p28_16_2_2_3
  · exact p28_16_2_2_4
  · exact p28_16_2_2_5
  · exact p28_16_2_2_6

private theorem p28_16_2_3 : sliceOK 28 16 [2, 3] 3=true := by decide +kernel

private theorem p28_16_2_4 : sliceOK 28 16 [2, 4] 4=true := by decide +kernel

private theorem p28_16_2_5 : sliceOK 28 16 [2, 5] 5=true := by decide +kernel

private theorem p28_16_2_6 : sliceOK 28 16 [2, 6] 6=true := by decide +kernel

theorem p28_16_2 : sliceOK 28 16 [2] 2=true := by
  apply split_slice [2] 2 (by decide)
  intro a lo hi
  change 2≤a at lo
  change a≤6 at hi
  have allowed : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p28_16_2_2
  · exact p28_16_2_3
  · exact p28_16_2_4
  · exact p28_16_2_5
  · exact p28_16_2_6

theorem p28_16_3 : sliceOK 28 16 [3] 3=true := by decide +kernel

theorem p28_16_4 : sliceOK 28 16 [4] 4=true := by decide +kernel

theorem p28_16_5 : sliceOK 28 16 [5] 5=true := by decide +kernel

theorem p28_16_6 : sliceOK 28 16 [6] 6=true := by decide +kernel

end Erdos556External.C8LateProfiles
