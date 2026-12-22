module
import all C8LateProfileBase

namespace Erdos556External.C8LateProfiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem p28_22_0_0 : sliceOK 28 22 [0, 0] 0=true := by decide +kernel

private theorem p28_22_0_1 : sliceOK 28 22 [0, 1] 1=true := by decide +kernel

private theorem p28_22_0_2 : sliceOK 28 22 [0, 2] 2=true := by decide +kernel

private theorem p28_22_0_3 : sliceOK 28 22 [0, 3] 3=true := by decide +kernel

private theorem p28_22_0_4 : sliceOK 28 22 [0, 4] 4=true := by decide +kernel

private theorem p28_22_0_5 : sliceOK 28 22 [0, 5] 5=true := by decide +kernel

private theorem p28_22_0_6 : sliceOK 28 22 [0, 6] 6=true := by decide +kernel

private theorem p28_22_0_7 : sliceOK 28 22 [0, 7] 7=true := by decide +kernel

private theorem p28_22_0_8 : sliceOK 28 22 [0, 8] 8=true := by decide +kernel

private theorem p28_22_0_9 : sliceOK 28 22 [0, 9] 9=true := by decide +kernel

private theorem p28_22_0 : sliceOK 28 22 [0] 0=true := by
  apply split_slice [0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤9 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p28_22_0_0
  · exact p28_22_0_1
  · exact p28_22_0_2
  · exact p28_22_0_3
  · exact p28_22_0_4
  · exact p28_22_0_5
  · exact p28_22_0_6
  · exact p28_22_0_7
  · exact p28_22_0_8
  · exact p28_22_0_9

private theorem p28_22_1_1 : sliceOK 28 22 [1, 1] 1=true := by decide +kernel

private theorem p28_22_1_2 : sliceOK 28 22 [1, 2] 2=true := by decide +kernel

private theorem p28_22_1_3 : sliceOK 28 22 [1, 3] 3=true := by decide +kernel

private theorem p28_22_1_4 : sliceOK 28 22 [1, 4] 4=true := by decide +kernel

private theorem p28_22_1_5 : sliceOK 28 22 [1, 5] 5=true := by decide +kernel

private theorem p28_22_1_6 : sliceOK 28 22 [1, 6] 6=true := by decide +kernel

private theorem p28_22_1_7 : sliceOK 28 22 [1, 7] 7=true := by decide +kernel

private theorem p28_22_1_8 : sliceOK 28 22 [1, 8] 8=true := by decide +kernel

private theorem p28_22_1_9 : sliceOK 28 22 [1, 9] 9=true := by decide +kernel

private theorem p28_22_1 : sliceOK 28 22 [1] 1=true := by
  apply split_slice [1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤9 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p28_22_1_1
  · exact p28_22_1_2
  · exact p28_22_1_3
  · exact p28_22_1_4
  · exact p28_22_1_5
  · exact p28_22_1_6
  · exact p28_22_1_7
  · exact p28_22_1_8
  · exact p28_22_1_9

private theorem p28_22_2 : sliceOK 28 22 [2] 2=true := by decide +kernel

private theorem p28_22_3 : sliceOK 28 22 [3] 3=true := by decide +kernel

private theorem p28_22_4 : sliceOK 28 22 [4] 4=true := by decide +kernel

private theorem p28_22_5 : sliceOK 28 22 [5] 5=true := by decide +kernel

private theorem p28_22_6 : sliceOK 28 22 [6] 6=true := by decide +kernel

private theorem p28_22_7 : sliceOK 28 22 [7] 7=true := by decide +kernel

private theorem p28_22_8 : sliceOK 28 22 [8] 8=true := by decide +kernel

private theorem p28_22_9 : sliceOK 28 22 [9] 9=true := by decide +kernel

theorem whole28Rim22 : sliceOK 28 22 [] 0=true := by
  apply split_slice [] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤9 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p28_22_0
  · exact p28_22_1
  · exact p28_22_2
  · exact p28_22_3
  · exact p28_22_4
  · exact p28_22_5
  · exact p28_22_6
  · exact p28_22_7
  · exact p28_22_8
  · exact p28_22_9

end Erdos556External.C8LateProfiles
