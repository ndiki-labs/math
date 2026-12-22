module
import all C8LateProfileBase

namespace Erdos556External.C8LateProfiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem p29_23_0_0 : sliceOK 29 23 [0, 0] 0=true := by decide +kernel

private theorem p29_23_0_1 : sliceOK 29 23 [0, 1] 1=true := by decide +kernel

private theorem p29_23_0_2 : sliceOK 29 23 [0, 2] 2=true := by decide +kernel

private theorem p29_23_0_3 : sliceOK 29 23 [0, 3] 3=true := by decide +kernel

private theorem p29_23_0_4 : sliceOK 29 23 [0, 4] 4=true := by decide +kernel

private theorem p29_23_0_5 : sliceOK 29 23 [0, 5] 5=true := by decide +kernel

private theorem p29_23_0_6 : sliceOK 29 23 [0, 6] 6=true := by decide +kernel

private theorem p29_23_0_7 : sliceOK 29 23 [0, 7] 7=true := by decide +kernel

private theorem p29_23_0_8 : sliceOK 29 23 [0, 8] 8=true := by decide +kernel

private theorem p29_23_0_9 : sliceOK 29 23 [0, 9] 9=true := by decide +kernel

private theorem p29_23_0 : sliceOK 29 23 [0] 0=true := by
  apply split_slice [0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤9 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_23_0_0
  · exact p29_23_0_1
  · exact p29_23_0_2
  · exact p29_23_0_3
  · exact p29_23_0_4
  · exact p29_23_0_5
  · exact p29_23_0_6
  · exact p29_23_0_7
  · exact p29_23_0_8
  · exact p29_23_0_9

private theorem p29_23_1_1 : sliceOK 29 23 [1, 1] 1=true := by decide +kernel

private theorem p29_23_1_2 : sliceOK 29 23 [1, 2] 2=true := by decide +kernel

private theorem p29_23_1_3 : sliceOK 29 23 [1, 3] 3=true := by decide +kernel

private theorem p29_23_1_4 : sliceOK 29 23 [1, 4] 4=true := by decide +kernel

private theorem p29_23_1_5 : sliceOK 29 23 [1, 5] 5=true := by decide +kernel

private theorem p29_23_1_6 : sliceOK 29 23 [1, 6] 6=true := by decide +kernel

private theorem p29_23_1_7 : sliceOK 29 23 [1, 7] 7=true := by decide +kernel

private theorem p29_23_1_8 : sliceOK 29 23 [1, 8] 8=true := by decide +kernel

private theorem p29_23_1_9 : sliceOK 29 23 [1, 9] 9=true := by decide +kernel

private theorem p29_23_1 : sliceOK 29 23 [1] 1=true := by
  apply split_slice [1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤9 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_23_1_1
  · exact p29_23_1_2
  · exact p29_23_1_3
  · exact p29_23_1_4
  · exact p29_23_1_5
  · exact p29_23_1_6
  · exact p29_23_1_7
  · exact p29_23_1_8
  · exact p29_23_1_9

private theorem p29_23_2 : sliceOK 29 23 [2] 2=true := by decide +kernel

private theorem p29_23_3 : sliceOK 29 23 [3] 3=true := by decide +kernel

private theorem p29_23_4 : sliceOK 29 23 [4] 4=true := by decide +kernel

private theorem p29_23_5 : sliceOK 29 23 [5] 5=true := by decide +kernel

private theorem p29_23_6 : sliceOK 29 23 [6] 6=true := by decide +kernel

private theorem p29_23_7 : sliceOK 29 23 [7] 7=true := by decide +kernel

private theorem p29_23_8 : sliceOK 29 23 [8] 8=true := by decide +kernel

private theorem p29_23_9 : sliceOK 29 23 [9] 9=true := by decide +kernel

theorem whole29Rim23 : sliceOK 29 23 [] 0=true := by
  apply split_slice [] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤9 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_23_0
  · exact p29_23_1
  · exact p29_23_2
  · exact p29_23_3
  · exact p29_23_4
  · exact p29_23_5
  · exact p29_23_6
  · exact p29_23_7
  · exact p29_23_8
  · exact p29_23_9

end Erdos556External.C8LateProfiles
