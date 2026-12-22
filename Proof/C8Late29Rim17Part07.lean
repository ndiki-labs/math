module
import all C8LateProfileBase

namespace Erdos556External.C8LateProfiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem p29_17_0_3_3 : sliceOK 29 17 [0, 3, 3] 3=true := by decide +kernel

private theorem p29_17_0_3_4 : sliceOK 29 17 [0, 3, 4] 4=true := by decide +kernel

private theorem p29_17_0_3_5 : sliceOK 29 17 [0, 3, 5] 5=true := by decide +kernel

private theorem p29_17_0_3_6 : sliceOK 29 17 [0, 3, 6] 6=true := by decide +kernel

private theorem p29_17_0_3_7 : sliceOK 29 17 [0, 3, 7] 7=true := by decide +kernel

theorem p29_17_0_3 : sliceOK 29 17 [0, 3] 3=true := by
  apply split_slice [0, 3] 3 (by decide)
  intro a lo hi
  change 3≤a at lo
  change a≤7 at hi
  have allowed : a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p29_17_0_3_3
  · exact p29_17_0_3_4
  · exact p29_17_0_3_5
  · exact p29_17_0_3_6
  · exact p29_17_0_3_7

theorem p29_17_0_4 : sliceOK 29 17 [0, 4] 4=true := by decide +kernel

theorem p29_17_0_5 : sliceOK 29 17 [0, 5] 5=true := by decide +kernel

theorem p29_17_0_6 : sliceOK 29 17 [0, 6] 6=true := by decide +kernel

theorem p29_17_0_7 : sliceOK 29 17 [0, 7] 7=true := by decide +kernel

private theorem p29_17_1_1_1_1_1_1_1 : sliceOK 29 17 [1, 1, 1, 1, 1, 1, 1] 1=true := by decide +kernel

private theorem p29_17_1_1_1_1_1_1_2 : sliceOK 29 17 [1, 1, 1, 1, 1, 1, 2] 2=true := by decide +kernel

private theorem p29_17_1_1_1_1_1_1_3 : sliceOK 29 17 [1, 1, 1, 1, 1, 1, 3] 3=true := by decide +kernel

private theorem p29_17_1_1_1_1_1_1_4 : sliceOK 29 17 [1, 1, 1, 1, 1, 1, 4] 4=true := by decide +kernel

private theorem p29_17_1_1_1_1_1_1_5 : sliceOK 29 17 [1, 1, 1, 1, 1, 1, 5] 5=true := by decide +kernel

private theorem p29_17_1_1_1_1_1_1_6 : sliceOK 29 17 [1, 1, 1, 1, 1, 1, 6] 6=true := by decide +kernel

private theorem p29_17_1_1_1_1_1_1_7 : sliceOK 29 17 [1, 1, 1, 1, 1, 1, 7] 7=true := by decide +kernel

private theorem p29_17_1_1_1_1_1_1 : sliceOK 29 17 [1, 1, 1, 1, 1, 1] 1=true := by
  apply split_slice [1, 1, 1, 1, 1, 1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤7 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_17_1_1_1_1_1_1_1
  · exact p29_17_1_1_1_1_1_1_2
  · exact p29_17_1_1_1_1_1_1_3
  · exact p29_17_1_1_1_1_1_1_4
  · exact p29_17_1_1_1_1_1_1_5
  · exact p29_17_1_1_1_1_1_1_6
  · exact p29_17_1_1_1_1_1_1_7

private theorem p29_17_1_1_1_1_1_2 : sliceOK 29 17 [1, 1, 1, 1, 1, 2] 2=true := by decide +kernel

private theorem p29_17_1_1_1_1_1_3 : sliceOK 29 17 [1, 1, 1, 1, 1, 3] 3=true := by decide +kernel

private theorem p29_17_1_1_1_1_1_4 : sliceOK 29 17 [1, 1, 1, 1, 1, 4] 4=true := by decide +kernel

private theorem p29_17_1_1_1_1_1_5 : sliceOK 29 17 [1, 1, 1, 1, 1, 5] 5=true := by decide +kernel

private theorem p29_17_1_1_1_1_1_6 : sliceOK 29 17 [1, 1, 1, 1, 1, 6] 6=true := by decide +kernel

private theorem p29_17_1_1_1_1_1_7 : sliceOK 29 17 [1, 1, 1, 1, 1, 7] 7=true := by decide +kernel

private theorem p29_17_1_1_1_1_1 : sliceOK 29 17 [1, 1, 1, 1, 1] 1=true := by
  apply split_slice [1, 1, 1, 1, 1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤7 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_17_1_1_1_1_1_1
  · exact p29_17_1_1_1_1_1_2
  · exact p29_17_1_1_1_1_1_3
  · exact p29_17_1_1_1_1_1_4
  · exact p29_17_1_1_1_1_1_5
  · exact p29_17_1_1_1_1_1_6
  · exact p29_17_1_1_1_1_1_7

private theorem p29_17_1_1_1_1_2 : sliceOK 29 17 [1, 1, 1, 1, 2] 2=true := by decide +kernel

private theorem p29_17_1_1_1_1_3 : sliceOK 29 17 [1, 1, 1, 1, 3] 3=true := by decide +kernel

private theorem p29_17_1_1_1_1_4 : sliceOK 29 17 [1, 1, 1, 1, 4] 4=true := by decide +kernel

private theorem p29_17_1_1_1_1_5 : sliceOK 29 17 [1, 1, 1, 1, 5] 5=true := by decide +kernel

private theorem p29_17_1_1_1_1_6 : sliceOK 29 17 [1, 1, 1, 1, 6] 6=true := by decide +kernel

private theorem p29_17_1_1_1_1_7 : sliceOK 29 17 [1, 1, 1, 1, 7] 7=true := by decide +kernel

private theorem p29_17_1_1_1_1 : sliceOK 29 17 [1, 1, 1, 1] 1=true := by
  apply split_slice [1, 1, 1, 1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤7 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_17_1_1_1_1_1
  · exact p29_17_1_1_1_1_2
  · exact p29_17_1_1_1_1_3
  · exact p29_17_1_1_1_1_4
  · exact p29_17_1_1_1_1_5
  · exact p29_17_1_1_1_1_6
  · exact p29_17_1_1_1_1_7

private theorem p29_17_1_1_1_2_2 : sliceOK 29 17 [1, 1, 1, 2, 2] 2=true := by decide +kernel

private theorem p29_17_1_1_1_2_3 : sliceOK 29 17 [1, 1, 1, 2, 3] 3=true := by decide +kernel

private theorem p29_17_1_1_1_2_4 : sliceOK 29 17 [1, 1, 1, 2, 4] 4=true := by decide +kernel

private theorem p29_17_1_1_1_2_5 : sliceOK 29 17 [1, 1, 1, 2, 5] 5=true := by decide +kernel

private theorem p29_17_1_1_1_2_6 : sliceOK 29 17 [1, 1, 1, 2, 6] 6=true := by decide +kernel

private theorem p29_17_1_1_1_2_7 : sliceOK 29 17 [1, 1, 1, 2, 7] 7=true := by decide +kernel

private theorem p29_17_1_1_1_2 : sliceOK 29 17 [1, 1, 1, 2] 2=true := by
  apply split_slice [1, 1, 1, 2] 2 (by decide)
  intro a lo hi
  change 2≤a at lo
  change a≤7 at hi
  have allowed : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_17_1_1_1_2_2
  · exact p29_17_1_1_1_2_3
  · exact p29_17_1_1_1_2_4
  · exact p29_17_1_1_1_2_5
  · exact p29_17_1_1_1_2_6
  · exact p29_17_1_1_1_2_7

private theorem p29_17_1_1_1_3 : sliceOK 29 17 [1, 1, 1, 3] 3=true := by decide +kernel

private theorem p29_17_1_1_1_4 : sliceOK 29 17 [1, 1, 1, 4] 4=true := by decide +kernel

private theorem p29_17_1_1_1_5 : sliceOK 29 17 [1, 1, 1, 5] 5=true := by decide +kernel

private theorem p29_17_1_1_1_6 : sliceOK 29 17 [1, 1, 1, 6] 6=true := by decide +kernel

private theorem p29_17_1_1_1_7 : sliceOK 29 17 [1, 1, 1, 7] 7=true := by decide +kernel

theorem p29_17_1_1_1 : sliceOK 29 17 [1, 1, 1] 1=true := by
  apply split_slice [1, 1, 1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤7 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_17_1_1_1_1
  · exact p29_17_1_1_1_2
  · exact p29_17_1_1_1_3
  · exact p29_17_1_1_1_4
  · exact p29_17_1_1_1_5
  · exact p29_17_1_1_1_6
  · exact p29_17_1_1_1_7

end Erdos556External.C8LateProfiles
