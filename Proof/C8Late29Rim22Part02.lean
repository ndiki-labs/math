module
import all C8LateProfileBase

namespace Erdos556External.C8LateProfiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem p29_22_1_1_1 : sliceOK 29 22 [1, 1, 1] 1=true := by decide +kernel

private theorem p29_22_1_1_2 : sliceOK 29 22 [1, 1, 2] 2=true := by decide +kernel

private theorem p29_22_1_1_3 : sliceOK 29 22 [1, 1, 3] 3=true := by decide +kernel

private theorem p29_22_1_1_4 : sliceOK 29 22 [1, 1, 4] 4=true := by decide +kernel

private theorem p29_22_1_1_5 : sliceOK 29 22 [1, 1, 5] 5=true := by decide +kernel

private theorem p29_22_1_1_6 : sliceOK 29 22 [1, 1, 6] 6=true := by decide +kernel

private theorem p29_22_1_1_7 : sliceOK 29 22 [1, 1, 7] 7=true := by decide +kernel

private theorem p29_22_1_1_8 : sliceOK 29 22 [1, 1, 8] 8=true := by decide +kernel

private theorem p29_22_1_1_9 : sliceOK 29 22 [1, 1, 9] 9=true := by decide +kernel

private theorem p29_22_1_1 : sliceOK 29 22 [1, 1] 1=true := by
  apply split_slice [1, 1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤9 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_22_1_1_1
  · exact p29_22_1_1_2
  · exact p29_22_1_1_3
  · exact p29_22_1_1_4
  · exact p29_22_1_1_5
  · exact p29_22_1_1_6
  · exact p29_22_1_1_7
  · exact p29_22_1_1_8
  · exact p29_22_1_1_9

private theorem p29_22_1_2 : sliceOK 29 22 [1, 2] 2=true := by decide +kernel

private theorem p29_22_1_3 : sliceOK 29 22 [1, 3] 3=true := by decide +kernel

private theorem p29_22_1_4 : sliceOK 29 22 [1, 4] 4=true := by decide +kernel

private theorem p29_22_1_5 : sliceOK 29 22 [1, 5] 5=true := by decide +kernel

private theorem p29_22_1_6 : sliceOK 29 22 [1, 6] 6=true := by decide +kernel

private theorem p29_22_1_7 : sliceOK 29 22 [1, 7] 7=true := by decide +kernel

private theorem p29_22_1_8 : sliceOK 29 22 [1, 8] 8=true := by decide +kernel

private theorem p29_22_1_9 : sliceOK 29 22 [1, 9] 9=true := by decide +kernel

theorem p29_22_1 : sliceOK 29 22 [1] 1=true := by
  apply split_slice [1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤9 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_22_1_1
  · exact p29_22_1_2
  · exact p29_22_1_3
  · exact p29_22_1_4
  · exact p29_22_1_5
  · exact p29_22_1_6
  · exact p29_22_1_7
  · exact p29_22_1_8
  · exact p29_22_1_9

private theorem p29_22_2_2 : sliceOK 29 22 [2, 2] 2=true := by decide +kernel

private theorem p29_22_2_3 : sliceOK 29 22 [2, 3] 3=true := by decide +kernel

private theorem p29_22_2_4 : sliceOK 29 22 [2, 4] 4=true := by decide +kernel

private theorem p29_22_2_5 : sliceOK 29 22 [2, 5] 5=true := by decide +kernel

private theorem p29_22_2_6 : sliceOK 29 22 [2, 6] 6=true := by decide +kernel

private theorem p29_22_2_7 : sliceOK 29 22 [2, 7] 7=true := by decide +kernel

private theorem p29_22_2_8 : sliceOK 29 22 [2, 8] 8=true := by decide +kernel

private theorem p29_22_2_9 : sliceOK 29 22 [2, 9] 9=true := by decide +kernel

theorem p29_22_2 : sliceOK 29 22 [2] 2=true := by
  apply split_slice [2] 2 (by decide)
  intro a lo hi
  change 2≤a at lo
  change a≤9 at hi
  have allowed : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_22_2_2
  · exact p29_22_2_3
  · exact p29_22_2_4
  · exact p29_22_2_5
  · exact p29_22_2_6
  · exact p29_22_2_7
  · exact p29_22_2_8
  · exact p29_22_2_9

private theorem p29_22_3_3 : sliceOK 29 22 [3, 3] 3=true := by decide +kernel

private theorem p29_22_3_4 : sliceOK 29 22 [3, 4] 4=true := by decide +kernel

private theorem p29_22_3_5 : sliceOK 29 22 [3, 5] 5=true := by decide +kernel

private theorem p29_22_3_6 : sliceOK 29 22 [3, 6] 6=true := by decide +kernel

private theorem p29_22_3_7 : sliceOK 29 22 [3, 7] 7=true := by decide +kernel

private theorem p29_22_3_8 : sliceOK 29 22 [3, 8] 8=true := by decide +kernel

private theorem p29_22_3_9 : sliceOK 29 22 [3, 9] 9=true := by decide +kernel

theorem p29_22_3 : sliceOK 29 22 [3] 3=true := by
  apply split_slice [3] 3 (by decide)
  intro a lo hi
  change 3≤a at lo
  change a≤9 at hi
  have allowed : a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_22_3_3
  · exact p29_22_3_4
  · exact p29_22_3_5
  · exact p29_22_3_6
  · exact p29_22_3_7
  · exact p29_22_3_8
  · exact p29_22_3_9

theorem p29_22_4 : sliceOK 29 22 [4] 4=true := by decide +kernel

theorem p29_22_5 : sliceOK 29 22 [5] 5=true := by decide +kernel

theorem p29_22_6 : sliceOK 29 22 [6] 6=true := by decide +kernel

theorem p29_22_7 : sliceOK 29 22 [7] 7=true := by decide +kernel

theorem p29_22_8 : sliceOK 29 22 [8] 8=true := by decide +kernel

theorem p29_22_9 : sliceOK 29 22 [9] 9=true := by decide +kernel

end Erdos556External.C8LateProfiles
