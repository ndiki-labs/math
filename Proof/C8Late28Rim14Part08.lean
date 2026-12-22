module
import all C8LateProfileBase

namespace Erdos556External.C8LateProfiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem p28_14_1_2_2_2_2 : sliceOK 28 14 [1, 2, 2, 2, 2] 2=true := by decide +kernel

private theorem p28_14_1_2_2_2_3 : sliceOK 28 14 [1, 2, 2, 2, 3] 3=true := by decide +kernel

private theorem p28_14_1_2_2_2_4 : sliceOK 28 14 [1, 2, 2, 2, 4] 4=true := by decide +kernel

private theorem p28_14_1_2_2_2_5 : sliceOK 28 14 [1, 2, 2, 2, 5] 5=true := by decide +kernel

private theorem p28_14_1_2_2_2_6 : sliceOK 28 14 [1, 2, 2, 2, 6] 6=true := by decide +kernel

private theorem p28_14_1_2_2_2 : sliceOK 28 14 [1, 2, 2, 2] 2=true := by
  apply split_slice [1, 2, 2, 2] 2 (by decide)
  intro a lo hi
  change 2≤a at lo
  change a≤6 at hi
  have allowed : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p28_14_1_2_2_2_2
  · exact p28_14_1_2_2_2_3
  · exact p28_14_1_2_2_2_4
  · exact p28_14_1_2_2_2_5
  · exact p28_14_1_2_2_2_6

private theorem p28_14_1_2_2_3 : sliceOK 28 14 [1, 2, 2, 3] 3=true := by decide +kernel

private theorem p28_14_1_2_2_4 : sliceOK 28 14 [1, 2, 2, 4] 4=true := by decide +kernel

private theorem p28_14_1_2_2_5 : sliceOK 28 14 [1, 2, 2, 5] 5=true := by decide +kernel

private theorem p28_14_1_2_2_6 : sliceOK 28 14 [1, 2, 2, 6] 6=true := by decide +kernel

private theorem p28_14_1_2_2 : sliceOK 28 14 [1, 2, 2] 2=true := by
  apply split_slice [1, 2, 2] 2 (by decide)
  intro a lo hi
  change 2≤a at lo
  change a≤6 at hi
  have allowed : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p28_14_1_2_2_2
  · exact p28_14_1_2_2_3
  · exact p28_14_1_2_2_4
  · exact p28_14_1_2_2_5
  · exact p28_14_1_2_2_6

private theorem p28_14_1_2_3 : sliceOK 28 14 [1, 2, 3] 3=true := by decide +kernel

private theorem p28_14_1_2_4 : sliceOK 28 14 [1, 2, 4] 4=true := by decide +kernel

private theorem p28_14_1_2_5 : sliceOK 28 14 [1, 2, 5] 5=true := by decide +kernel

private theorem p28_14_1_2_6 : sliceOK 28 14 [1, 2, 6] 6=true := by decide +kernel

theorem p28_14_1_2 : sliceOK 28 14 [1, 2] 2=true := by
  apply split_slice [1, 2] 2 (by decide)
  intro a lo hi
  change 2≤a at lo
  change a≤6 at hi
  have allowed : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p28_14_1_2_2
  · exact p28_14_1_2_3
  · exact p28_14_1_2_4
  · exact p28_14_1_2_5
  · exact p28_14_1_2_6

theorem p28_14_1_3 : sliceOK 28 14 [1, 3] 3=true := by decide +kernel

theorem p28_14_1_4 : sliceOK 28 14 [1, 4] 4=true := by decide +kernel

theorem p28_14_1_5 : sliceOK 28 14 [1, 5] 5=true := by decide +kernel

theorem p28_14_1_6 : sliceOK 28 14 [1, 6] 6=true := by decide +kernel

private theorem p28_14_2_2_2_2_2 : sliceOK 28 14 [2, 2, 2, 2, 2] 2=true := by decide +kernel

private theorem p28_14_2_2_2_2_3 : sliceOK 28 14 [2, 2, 2, 2, 3] 3=true := by decide +kernel

private theorem p28_14_2_2_2_2_4 : sliceOK 28 14 [2, 2, 2, 2, 4] 4=true := by decide +kernel

private theorem p28_14_2_2_2_2_5 : sliceOK 28 14 [2, 2, 2, 2, 5] 5=true := by decide +kernel

private theorem p28_14_2_2_2_2_6 : sliceOK 28 14 [2, 2, 2, 2, 6] 6=true := by decide +kernel

private theorem p28_14_2_2_2_2 : sliceOK 28 14 [2, 2, 2, 2] 2=true := by
  apply split_slice [2, 2, 2, 2] 2 (by decide)
  intro a lo hi
  change 2≤a at lo
  change a≤6 at hi
  have allowed : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p28_14_2_2_2_2_2
  · exact p28_14_2_2_2_2_3
  · exact p28_14_2_2_2_2_4
  · exact p28_14_2_2_2_2_5
  · exact p28_14_2_2_2_2_6

private theorem p28_14_2_2_2_3 : sliceOK 28 14 [2, 2, 2, 3] 3=true := by decide +kernel

private theorem p28_14_2_2_2_4 : sliceOK 28 14 [2, 2, 2, 4] 4=true := by decide +kernel

private theorem p28_14_2_2_2_5 : sliceOK 28 14 [2, 2, 2, 5] 5=true := by decide +kernel

private theorem p28_14_2_2_2_6 : sliceOK 28 14 [2, 2, 2, 6] 6=true := by decide +kernel

private theorem p28_14_2_2_2 : sliceOK 28 14 [2, 2, 2] 2=true := by
  apply split_slice [2, 2, 2] 2 (by decide)
  intro a lo hi
  change 2≤a at lo
  change a≤6 at hi
  have allowed : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p28_14_2_2_2_2
  · exact p28_14_2_2_2_3
  · exact p28_14_2_2_2_4
  · exact p28_14_2_2_2_5
  · exact p28_14_2_2_2_6

private theorem p28_14_2_2_3 : sliceOK 28 14 [2, 2, 3] 3=true := by decide +kernel

private theorem p28_14_2_2_4 : sliceOK 28 14 [2, 2, 4] 4=true := by decide +kernel

private theorem p28_14_2_2_5 : sliceOK 28 14 [2, 2, 5] 5=true := by decide +kernel

private theorem p28_14_2_2_6 : sliceOK 28 14 [2, 2, 6] 6=true := by decide +kernel

private theorem p28_14_2_2 : sliceOK 28 14 [2, 2] 2=true := by
  apply split_slice [2, 2] 2 (by decide)
  intro a lo hi
  change 2≤a at lo
  change a≤6 at hi
  have allowed : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p28_14_2_2_2
  · exact p28_14_2_2_3
  · exact p28_14_2_2_4
  · exact p28_14_2_2_5
  · exact p28_14_2_2_6

private theorem p28_14_2_3 : sliceOK 28 14 [2, 3] 3=true := by decide +kernel

private theorem p28_14_2_4 : sliceOK 28 14 [2, 4] 4=true := by decide +kernel

private theorem p28_14_2_5 : sliceOK 28 14 [2, 5] 5=true := by decide +kernel

private theorem p28_14_2_6 : sliceOK 28 14 [2, 6] 6=true := by decide +kernel

theorem p28_14_2 : sliceOK 28 14 [2] 2=true := by
  apply split_slice [2] 2 (by decide)
  intro a lo hi
  change 2≤a at lo
  change a≤6 at hi
  have allowed : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p28_14_2_2
  · exact p28_14_2_3
  · exact p28_14_2_4
  · exact p28_14_2_5
  · exact p28_14_2_6

theorem p28_14_3 : sliceOK 28 14 [3] 3=true := by decide +kernel

theorem p28_14_4 : sliceOK 28 14 [4] 4=true := by decide +kernel

theorem p28_14_5 : sliceOK 28 14 [5] 5=true := by decide +kernel

theorem p28_14_6 : sliceOK 28 14 [6] 6=true := by decide +kernel

end Erdos556External.C8LateProfiles
