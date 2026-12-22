module
import all C8LateProfileBase

namespace Erdos556External.C8LateProfiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem p29_14_0_1_2_2_2_2 : sliceOK 29 14 [0, 1, 2, 2, 2, 2] 2=true := by decide +kernel

private theorem p29_14_0_1_2_2_2_3 : sliceOK 29 14 [0, 1, 2, 2, 2, 3] 3=true := by decide +kernel

private theorem p29_14_0_1_2_2_2_4 : sliceOK 29 14 [0, 1, 2, 2, 2, 4] 4=true := by decide +kernel

private theorem p29_14_0_1_2_2_2_5 : sliceOK 29 14 [0, 1, 2, 2, 2, 5] 5=true := by decide +kernel

private theorem p29_14_0_1_2_2_2_6 : sliceOK 29 14 [0, 1, 2, 2, 2, 6] 6=true := by decide +kernel

private theorem p29_14_0_1_2_2_2 : sliceOK 29 14 [0, 1, 2, 2, 2] 2=true := by
  apply split_slice [0, 1, 2, 2, 2] 2 (by decide)
  intro a lo hi
  change 2≤a at lo
  change a≤6 at hi
  have allowed : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p29_14_0_1_2_2_2_2
  · exact p29_14_0_1_2_2_2_3
  · exact p29_14_0_1_2_2_2_4
  · exact p29_14_0_1_2_2_2_5
  · exact p29_14_0_1_2_2_2_6

private theorem p29_14_0_1_2_2_3 : sliceOK 29 14 [0, 1, 2, 2, 3] 3=true := by decide +kernel

private theorem p29_14_0_1_2_2_4 : sliceOK 29 14 [0, 1, 2, 2, 4] 4=true := by decide +kernel

private theorem p29_14_0_1_2_2_5 : sliceOK 29 14 [0, 1, 2, 2, 5] 5=true := by decide +kernel

private theorem p29_14_0_1_2_2_6 : sliceOK 29 14 [0, 1, 2, 2, 6] 6=true := by decide +kernel

private theorem p29_14_0_1_2_2 : sliceOK 29 14 [0, 1, 2, 2] 2=true := by
  apply split_slice [0, 1, 2, 2] 2 (by decide)
  intro a lo hi
  change 2≤a at lo
  change a≤6 at hi
  have allowed : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p29_14_0_1_2_2_2
  · exact p29_14_0_1_2_2_3
  · exact p29_14_0_1_2_2_4
  · exact p29_14_0_1_2_2_5
  · exact p29_14_0_1_2_2_6

private theorem p29_14_0_1_2_3 : sliceOK 29 14 [0, 1, 2, 3] 3=true := by decide +kernel

private theorem p29_14_0_1_2_4 : sliceOK 29 14 [0, 1, 2, 4] 4=true := by decide +kernel

private theorem p29_14_0_1_2_5 : sliceOK 29 14 [0, 1, 2, 5] 5=true := by decide +kernel

private theorem p29_14_0_1_2_6 : sliceOK 29 14 [0, 1, 2, 6] 6=true := by decide +kernel

theorem p29_14_0_1_2 : sliceOK 29 14 [0, 1, 2] 2=true := by
  apply split_slice [0, 1, 2] 2 (by decide)
  intro a lo hi
  change 2≤a at lo
  change a≤6 at hi
  have allowed : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p29_14_0_1_2_2
  · exact p29_14_0_1_2_3
  · exact p29_14_0_1_2_4
  · exact p29_14_0_1_2_5
  · exact p29_14_0_1_2_6

theorem p29_14_0_1_3 : sliceOK 29 14 [0, 1, 3] 3=true := by decide +kernel

theorem p29_14_0_1_4 : sliceOK 29 14 [0, 1, 4] 4=true := by decide +kernel

theorem p29_14_0_1_5 : sliceOK 29 14 [0, 1, 5] 5=true := by decide +kernel

theorem p29_14_0_1_6 : sliceOK 29 14 [0, 1, 6] 6=true := by decide +kernel

private theorem p29_14_0_2_2_2_2_2 : sliceOK 29 14 [0, 2, 2, 2, 2, 2] 2=true := by decide +kernel

private theorem p29_14_0_2_2_2_2_3 : sliceOK 29 14 [0, 2, 2, 2, 2, 3] 3=true := by decide +kernel

private theorem p29_14_0_2_2_2_2_4 : sliceOK 29 14 [0, 2, 2, 2, 2, 4] 4=true := by decide +kernel

private theorem p29_14_0_2_2_2_2_5 : sliceOK 29 14 [0, 2, 2, 2, 2, 5] 5=true := by decide +kernel

private theorem p29_14_0_2_2_2_2_6 : sliceOK 29 14 [0, 2, 2, 2, 2, 6] 6=true := by decide +kernel

private theorem p29_14_0_2_2_2_2 : sliceOK 29 14 [0, 2, 2, 2, 2] 2=true := by
  apply split_slice [0, 2, 2, 2, 2] 2 (by decide)
  intro a lo hi
  change 2≤a at lo
  change a≤6 at hi
  have allowed : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p29_14_0_2_2_2_2_2
  · exact p29_14_0_2_2_2_2_3
  · exact p29_14_0_2_2_2_2_4
  · exact p29_14_0_2_2_2_2_5
  · exact p29_14_0_2_2_2_2_6

private theorem p29_14_0_2_2_2_3 : sliceOK 29 14 [0, 2, 2, 2, 3] 3=true := by decide +kernel

private theorem p29_14_0_2_2_2_4 : sliceOK 29 14 [0, 2, 2, 2, 4] 4=true := by decide +kernel

private theorem p29_14_0_2_2_2_5 : sliceOK 29 14 [0, 2, 2, 2, 5] 5=true := by decide +kernel

private theorem p29_14_0_2_2_2_6 : sliceOK 29 14 [0, 2, 2, 2, 6] 6=true := by decide +kernel

private theorem p29_14_0_2_2_2 : sliceOK 29 14 [0, 2, 2, 2] 2=true := by
  apply split_slice [0, 2, 2, 2] 2 (by decide)
  intro a lo hi
  change 2≤a at lo
  change a≤6 at hi
  have allowed : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p29_14_0_2_2_2_2
  · exact p29_14_0_2_2_2_3
  · exact p29_14_0_2_2_2_4
  · exact p29_14_0_2_2_2_5
  · exact p29_14_0_2_2_2_6

private theorem p29_14_0_2_2_3 : sliceOK 29 14 [0, 2, 2, 3] 3=true := by decide +kernel

private theorem p29_14_0_2_2_4 : sliceOK 29 14 [0, 2, 2, 4] 4=true := by decide +kernel

private theorem p29_14_0_2_2_5 : sliceOK 29 14 [0, 2, 2, 5] 5=true := by decide +kernel

private theorem p29_14_0_2_2_6 : sliceOK 29 14 [0, 2, 2, 6] 6=true := by decide +kernel

private theorem p29_14_0_2_2 : sliceOK 29 14 [0, 2, 2] 2=true := by
  apply split_slice [0, 2, 2] 2 (by decide)
  intro a lo hi
  change 2≤a at lo
  change a≤6 at hi
  have allowed : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p29_14_0_2_2_2
  · exact p29_14_0_2_2_3
  · exact p29_14_0_2_2_4
  · exact p29_14_0_2_2_5
  · exact p29_14_0_2_2_6

private theorem p29_14_0_2_3 : sliceOK 29 14 [0, 2, 3] 3=true := by decide +kernel

private theorem p29_14_0_2_4 : sliceOK 29 14 [0, 2, 4] 4=true := by decide +kernel

private theorem p29_14_0_2_5 : sliceOK 29 14 [0, 2, 5] 5=true := by decide +kernel

private theorem p29_14_0_2_6 : sliceOK 29 14 [0, 2, 6] 6=true := by decide +kernel

theorem p29_14_0_2 : sliceOK 29 14 [0, 2] 2=true := by
  apply split_slice [0, 2] 2 (by decide)
  intro a lo hi
  change 2≤a at lo
  change a≤6 at hi
  have allowed : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p29_14_0_2_2
  · exact p29_14_0_2_3
  · exact p29_14_0_2_4
  · exact p29_14_0_2_5
  · exact p29_14_0_2_6

theorem p29_14_0_3 : sliceOK 29 14 [0, 3] 3=true := by decide +kernel

theorem p29_14_0_4 : sliceOK 29 14 [0, 4] 4=true := by decide +kernel

theorem p29_14_0_5 : sliceOK 29 14 [0, 5] 5=true := by decide +kernel

theorem p29_14_0_6 : sliceOK 29 14 [0, 6] 6=true := by decide +kernel

end Erdos556External.C8LateProfiles
