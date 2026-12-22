module
import all C8LateProfileBase

namespace Erdos556External.C8LateProfiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem p29_17_1_3_3 : sliceOK 29 17 [1, 3, 3] 3=true := by decide +kernel

private theorem p29_17_1_3_4 : sliceOK 29 17 [1, 3, 4] 4=true := by decide +kernel

private theorem p29_17_1_3_5 : sliceOK 29 17 [1, 3, 5] 5=true := by decide +kernel

private theorem p29_17_1_3_6 : sliceOK 29 17 [1, 3, 6] 6=true := by decide +kernel

private theorem p29_17_1_3_7 : sliceOK 29 17 [1, 3, 7] 7=true := by decide +kernel

theorem p29_17_1_3 : sliceOK 29 17 [1, 3] 3=true := by
  apply split_slice [1, 3] 3 (by decide)
  intro a lo hi
  change 3≤a at lo
  change a≤7 at hi
  have allowed : a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p29_17_1_3_3
  · exact p29_17_1_3_4
  · exact p29_17_1_3_5
  · exact p29_17_1_3_6
  · exact p29_17_1_3_7

theorem p29_17_1_4 : sliceOK 29 17 [1, 4] 4=true := by decide +kernel

theorem p29_17_1_5 : sliceOK 29 17 [1, 5] 5=true := by decide +kernel

theorem p29_17_1_6 : sliceOK 29 17 [1, 6] 6=true := by decide +kernel

theorem p29_17_1_7 : sliceOK 29 17 [1, 7] 7=true := by decide +kernel

private theorem p29_17_2_2_2_2_2 : sliceOK 29 17 [2, 2, 2, 2, 2] 2=true := by decide +kernel

private theorem p29_17_2_2_2_2_3 : sliceOK 29 17 [2, 2, 2, 2, 3] 3=true := by decide +kernel

private theorem p29_17_2_2_2_2_4 : sliceOK 29 17 [2, 2, 2, 2, 4] 4=true := by decide +kernel

private theorem p29_17_2_2_2_2_5 : sliceOK 29 17 [2, 2, 2, 2, 5] 5=true := by decide +kernel

private theorem p29_17_2_2_2_2_6 : sliceOK 29 17 [2, 2, 2, 2, 6] 6=true := by decide +kernel

private theorem p29_17_2_2_2_2_7 : sliceOK 29 17 [2, 2, 2, 2, 7] 7=true := by decide +kernel

private theorem p29_17_2_2_2_2 : sliceOK 29 17 [2, 2, 2, 2] 2=true := by
  apply split_slice [2, 2, 2, 2] 2 (by decide)
  intro a lo hi
  change 2≤a at lo
  change a≤7 at hi
  have allowed : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_17_2_2_2_2_2
  · exact p29_17_2_2_2_2_3
  · exact p29_17_2_2_2_2_4
  · exact p29_17_2_2_2_2_5
  · exact p29_17_2_2_2_2_6
  · exact p29_17_2_2_2_2_7

private theorem p29_17_2_2_2_3 : sliceOK 29 17 [2, 2, 2, 3] 3=true := by decide +kernel

private theorem p29_17_2_2_2_4 : sliceOK 29 17 [2, 2, 2, 4] 4=true := by decide +kernel

private theorem p29_17_2_2_2_5 : sliceOK 29 17 [2, 2, 2, 5] 5=true := by decide +kernel

private theorem p29_17_2_2_2_6 : sliceOK 29 17 [2, 2, 2, 6] 6=true := by decide +kernel

private theorem p29_17_2_2_2_7 : sliceOK 29 17 [2, 2, 2, 7] 7=true := by decide +kernel

private theorem p29_17_2_2_2 : sliceOK 29 17 [2, 2, 2] 2=true := by
  apply split_slice [2, 2, 2] 2 (by decide)
  intro a lo hi
  change 2≤a at lo
  change a≤7 at hi
  have allowed : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_17_2_2_2_2
  · exact p29_17_2_2_2_3
  · exact p29_17_2_2_2_4
  · exact p29_17_2_2_2_5
  · exact p29_17_2_2_2_6
  · exact p29_17_2_2_2_7

private theorem p29_17_2_2_3 : sliceOK 29 17 [2, 2, 3] 3=true := by decide +kernel

private theorem p29_17_2_2_4 : sliceOK 29 17 [2, 2, 4] 4=true := by decide +kernel

private theorem p29_17_2_2_5 : sliceOK 29 17 [2, 2, 5] 5=true := by decide +kernel

private theorem p29_17_2_2_6 : sliceOK 29 17 [2, 2, 6] 6=true := by decide +kernel

private theorem p29_17_2_2_7 : sliceOK 29 17 [2, 2, 7] 7=true := by decide +kernel

private theorem p29_17_2_2 : sliceOK 29 17 [2, 2] 2=true := by
  apply split_slice [2, 2] 2 (by decide)
  intro a lo hi
  change 2≤a at lo
  change a≤7 at hi
  have allowed : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_17_2_2_2
  · exact p29_17_2_2_3
  · exact p29_17_2_2_4
  · exact p29_17_2_2_5
  · exact p29_17_2_2_6
  · exact p29_17_2_2_7

private theorem p29_17_2_3_3 : sliceOK 29 17 [2, 3, 3] 3=true := by decide +kernel

private theorem p29_17_2_3_4 : sliceOK 29 17 [2, 3, 4] 4=true := by decide +kernel

private theorem p29_17_2_3_5 : sliceOK 29 17 [2, 3, 5] 5=true := by decide +kernel

private theorem p29_17_2_3_6 : sliceOK 29 17 [2, 3, 6] 6=true := by decide +kernel

private theorem p29_17_2_3_7 : sliceOK 29 17 [2, 3, 7] 7=true := by decide +kernel

private theorem p29_17_2_3 : sliceOK 29 17 [2, 3] 3=true := by
  apply split_slice [2, 3] 3 (by decide)
  intro a lo hi
  change 3≤a at lo
  change a≤7 at hi
  have allowed : a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p29_17_2_3_3
  · exact p29_17_2_3_4
  · exact p29_17_2_3_5
  · exact p29_17_2_3_6
  · exact p29_17_2_3_7

private theorem p29_17_2_4 : sliceOK 29 17 [2, 4] 4=true := by decide +kernel

private theorem p29_17_2_5 : sliceOK 29 17 [2, 5] 5=true := by decide +kernel

private theorem p29_17_2_6 : sliceOK 29 17 [2, 6] 6=true := by decide +kernel

private theorem p29_17_2_7 : sliceOK 29 17 [2, 7] 7=true := by decide +kernel

theorem p29_17_2 : sliceOK 29 17 [2] 2=true := by
  apply split_slice [2] 2 (by decide)
  intro a lo hi
  change 2≤a at lo
  change a≤7 at hi
  have allowed : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_17_2_2
  · exact p29_17_2_3
  · exact p29_17_2_4
  · exact p29_17_2_5
  · exact p29_17_2_6
  · exact p29_17_2_7

end Erdos556External.C8LateProfiles
