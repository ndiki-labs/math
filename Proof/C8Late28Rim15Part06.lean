module
import all C8LateProfileBase

namespace Erdos556External.C8LateProfiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem p28_15_2_2_2_2 : sliceOK 28 15 [2, 2, 2, 2] 2=true := by decide +kernel

private theorem p28_15_2_2_2_3 : sliceOK 28 15 [2, 2, 2, 3] 3=true := by decide +kernel

private theorem p28_15_2_2_2_4 : sliceOK 28 15 [2, 2, 2, 4] 4=true := by decide +kernel

private theorem p28_15_2_2_2_5 : sliceOK 28 15 [2, 2, 2, 5] 5=true := by decide +kernel

private theorem p28_15_2_2_2_6 : sliceOK 28 15 [2, 2, 2, 6] 6=true := by decide +kernel

private theorem p28_15_2_2_2 : sliceOK 28 15 [2, 2, 2] 2=true := by
  apply split_slice [2, 2, 2] 2 (by decide)
  intro a lo hi
  change 2≤a at lo
  change a≤6 at hi
  have allowed : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p28_15_2_2_2_2
  · exact p28_15_2_2_2_3
  · exact p28_15_2_2_2_4
  · exact p28_15_2_2_2_5
  · exact p28_15_2_2_2_6

private theorem p28_15_2_2_3 : sliceOK 28 15 [2, 2, 3] 3=true := by decide +kernel

private theorem p28_15_2_2_4 : sliceOK 28 15 [2, 2, 4] 4=true := by decide +kernel

private theorem p28_15_2_2_5 : sliceOK 28 15 [2, 2, 5] 5=true := by decide +kernel

private theorem p28_15_2_2_6 : sliceOK 28 15 [2, 2, 6] 6=true := by decide +kernel

private theorem p28_15_2_2 : sliceOK 28 15 [2, 2] 2=true := by
  apply split_slice [2, 2] 2 (by decide)
  intro a lo hi
  change 2≤a at lo
  change a≤6 at hi
  have allowed : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p28_15_2_2_2
  · exact p28_15_2_2_3
  · exact p28_15_2_2_4
  · exact p28_15_2_2_5
  · exact p28_15_2_2_6

private theorem p28_15_2_3 : sliceOK 28 15 [2, 3] 3=true := by decide +kernel

private theorem p28_15_2_4 : sliceOK 28 15 [2, 4] 4=true := by decide +kernel

private theorem p28_15_2_5 : sliceOK 28 15 [2, 5] 5=true := by decide +kernel

private theorem p28_15_2_6 : sliceOK 28 15 [2, 6] 6=true := by decide +kernel

theorem p28_15_2 : sliceOK 28 15 [2] 2=true := by
  apply split_slice [2] 2 (by decide)
  intro a lo hi
  change 2≤a at lo
  change a≤6 at hi
  have allowed : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p28_15_2_2
  · exact p28_15_2_3
  · exact p28_15_2_4
  · exact p28_15_2_5
  · exact p28_15_2_6

theorem p28_15_3 : sliceOK 28 15 [3] 3=true := by decide +kernel

theorem p28_15_4 : sliceOK 28 15 [4] 4=true := by decide +kernel

theorem p28_15_5 : sliceOK 28 15 [5] 5=true := by decide +kernel

theorem p28_15_6 : sliceOK 28 15 [6] 6=true := by decide +kernel

end Erdos556External.C8LateProfiles
