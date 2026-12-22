module
import all C8LateProfileBase

namespace Erdos556External.C8LateProfiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem p28_21_1_1_1 : sliceOK 28 21 [1, 1, 1] 1=true := by decide +kernel

private theorem p28_21_1_1_2 : sliceOK 28 21 [1, 1, 2] 2=true := by decide +kernel

private theorem p28_21_1_1_3 : sliceOK 28 21 [1, 1, 3] 3=true := by decide +kernel

private theorem p28_21_1_1_4 : sliceOK 28 21 [1, 1, 4] 4=true := by decide +kernel

private theorem p28_21_1_1_5 : sliceOK 28 21 [1, 1, 5] 5=true := by decide +kernel

private theorem p28_21_1_1_6 : sliceOK 28 21 [1, 1, 6] 6=true := by decide +kernel

private theorem p28_21_1_1_7 : sliceOK 28 21 [1, 1, 7] 7=true := by decide +kernel

private theorem p28_21_1_1_8 : sliceOK 28 21 [1, 1, 8] 8=true := by decide +kernel

private theorem p28_21_1_1_9 : sliceOK 28 21 [1, 1, 9] 9=true := by decide +kernel

private theorem p28_21_1_1 : sliceOK 28 21 [1, 1] 1=true := by
  apply split_slice [1, 1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤9 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p28_21_1_1_1
  · exact p28_21_1_1_2
  · exact p28_21_1_1_3
  · exact p28_21_1_1_4
  · exact p28_21_1_1_5
  · exact p28_21_1_1_6
  · exact p28_21_1_1_7
  · exact p28_21_1_1_8
  · exact p28_21_1_1_9

private theorem p28_21_1_2 : sliceOK 28 21 [1, 2] 2=true := by decide +kernel

private theorem p28_21_1_3 : sliceOK 28 21 [1, 3] 3=true := by decide +kernel

private theorem p28_21_1_4 : sliceOK 28 21 [1, 4] 4=true := by decide +kernel

private theorem p28_21_1_5 : sliceOK 28 21 [1, 5] 5=true := by decide +kernel

private theorem p28_21_1_6 : sliceOK 28 21 [1, 6] 6=true := by decide +kernel

private theorem p28_21_1_7 : sliceOK 28 21 [1, 7] 7=true := by decide +kernel

private theorem p28_21_1_8 : sliceOK 28 21 [1, 8] 8=true := by decide +kernel

private theorem p28_21_1_9 : sliceOK 28 21 [1, 9] 9=true := by decide +kernel

theorem p28_21_1 : sliceOK 28 21 [1] 1=true := by
  apply split_slice [1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤9 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p28_21_1_1
  · exact p28_21_1_2
  · exact p28_21_1_3
  · exact p28_21_1_4
  · exact p28_21_1_5
  · exact p28_21_1_6
  · exact p28_21_1_7
  · exact p28_21_1_8
  · exact p28_21_1_9

private theorem p28_21_2_2 : sliceOK 28 21 [2, 2] 2=true := by decide +kernel

private theorem p28_21_2_3 : sliceOK 28 21 [2, 3] 3=true := by decide +kernel

private theorem p28_21_2_4 : sliceOK 28 21 [2, 4] 4=true := by decide +kernel

private theorem p28_21_2_5 : sliceOK 28 21 [2, 5] 5=true := by decide +kernel

private theorem p28_21_2_6 : sliceOK 28 21 [2, 6] 6=true := by decide +kernel

private theorem p28_21_2_7 : sliceOK 28 21 [2, 7] 7=true := by decide +kernel

private theorem p28_21_2_8 : sliceOK 28 21 [2, 8] 8=true := by decide +kernel

private theorem p28_21_2_9 : sliceOK 28 21 [2, 9] 9=true := by decide +kernel

theorem p28_21_2 : sliceOK 28 21 [2] 2=true := by
  apply split_slice [2] 2 (by decide)
  intro a lo hi
  change 2≤a at lo
  change a≤9 at hi
  have allowed : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p28_21_2_2
  · exact p28_21_2_3
  · exact p28_21_2_4
  · exact p28_21_2_5
  · exact p28_21_2_6
  · exact p28_21_2_7
  · exact p28_21_2_8
  · exact p28_21_2_9

private theorem p28_21_3_3 : sliceOK 28 21 [3, 3] 3=true := by decide +kernel

private theorem p28_21_3_4 : sliceOK 28 21 [3, 4] 4=true := by decide +kernel

private theorem p28_21_3_5 : sliceOK 28 21 [3, 5] 5=true := by decide +kernel

private theorem p28_21_3_6 : sliceOK 28 21 [3, 6] 6=true := by decide +kernel

private theorem p28_21_3_7 : sliceOK 28 21 [3, 7] 7=true := by decide +kernel

private theorem p28_21_3_8 : sliceOK 28 21 [3, 8] 8=true := by decide +kernel

private theorem p28_21_3_9 : sliceOK 28 21 [3, 9] 9=true := by decide +kernel

theorem p28_21_3 : sliceOK 28 21 [3] 3=true := by
  apply split_slice [3] 3 (by decide)
  intro a lo hi
  change 3≤a at lo
  change a≤9 at hi
  have allowed : a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p28_21_3_3
  · exact p28_21_3_4
  · exact p28_21_3_5
  · exact p28_21_3_6
  · exact p28_21_3_7
  · exact p28_21_3_8
  · exact p28_21_3_9

theorem p28_21_4 : sliceOK 28 21 [4] 4=true := by decide +kernel

theorem p28_21_5 : sliceOK 28 21 [5] 5=true := by decide +kernel

theorem p28_21_6 : sliceOK 28 21 [6] 6=true := by decide +kernel

theorem p28_21_7 : sliceOK 28 21 [7] 7=true := by decide +kernel

theorem p28_21_8 : sliceOK 28 21 [8] 8=true := by decide +kernel

theorem p28_21_9 : sliceOK 28 21 [9] 9=true := by decide +kernel

end Erdos556External.C8LateProfiles
