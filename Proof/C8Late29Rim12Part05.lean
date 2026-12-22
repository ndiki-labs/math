module
import all C8LateProfileBase

namespace Erdos556External.C8LateProfiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem p29_12_1_1_1_1_1_1_1_1 : sliceOK 29 12 [1, 1, 1, 1, 1, 1, 1, 1] 1=true := by decide +kernel

private theorem p29_12_1_1_1_1_1_1_1_2 : sliceOK 29 12 [1, 1, 1, 1, 1, 1, 1, 2] 2=true := by decide +kernel

private theorem p29_12_1_1_1_1_1_1_1_3 : sliceOK 29 12 [1, 1, 1, 1, 1, 1, 1, 3] 3=true := by decide +kernel

private theorem p29_12_1_1_1_1_1_1_1_4 : sliceOK 29 12 [1, 1, 1, 1, 1, 1, 1, 4] 4=true := by decide +kernel

private theorem p29_12_1_1_1_1_1_1_1_5 : sliceOK 29 12 [1, 1, 1, 1, 1, 1, 1, 5] 5=true := by decide +kernel

private theorem p29_12_1_1_1_1_1_1_1 : sliceOK 29 12 [1, 1, 1, 1, 1, 1, 1] 1=true := by
  apply split_slice [1, 1, 1, 1, 1, 1, 1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤5 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p29_12_1_1_1_1_1_1_1_1
  · exact p29_12_1_1_1_1_1_1_1_2
  · exact p29_12_1_1_1_1_1_1_1_3
  · exact p29_12_1_1_1_1_1_1_1_4
  · exact p29_12_1_1_1_1_1_1_1_5

private theorem p29_12_1_1_1_1_1_1_2 : sliceOK 29 12 [1, 1, 1, 1, 1, 1, 2] 2=true := by decide +kernel

private theorem p29_12_1_1_1_1_1_1_3 : sliceOK 29 12 [1, 1, 1, 1, 1, 1, 3] 3=true := by decide +kernel

private theorem p29_12_1_1_1_1_1_1_4 : sliceOK 29 12 [1, 1, 1, 1, 1, 1, 4] 4=true := by decide +kernel

private theorem p29_12_1_1_1_1_1_1_5 : sliceOK 29 12 [1, 1, 1, 1, 1, 1, 5] 5=true := by decide +kernel

private theorem p29_12_1_1_1_1_1_1 : sliceOK 29 12 [1, 1, 1, 1, 1, 1] 1=true := by
  apply split_slice [1, 1, 1, 1, 1, 1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤5 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p29_12_1_1_1_1_1_1_1
  · exact p29_12_1_1_1_1_1_1_2
  · exact p29_12_1_1_1_1_1_1_3
  · exact p29_12_1_1_1_1_1_1_4
  · exact p29_12_1_1_1_1_1_1_5

private theorem p29_12_1_1_1_1_1_2 : sliceOK 29 12 [1, 1, 1, 1, 1, 2] 2=true := by decide +kernel

private theorem p29_12_1_1_1_1_1_3 : sliceOK 29 12 [1, 1, 1, 1, 1, 3] 3=true := by decide +kernel

private theorem p29_12_1_1_1_1_1_4 : sliceOK 29 12 [1, 1, 1, 1, 1, 4] 4=true := by decide +kernel

private theorem p29_12_1_1_1_1_1_5 : sliceOK 29 12 [1, 1, 1, 1, 1, 5] 5=true := by decide +kernel

private theorem p29_12_1_1_1_1_1 : sliceOK 29 12 [1, 1, 1, 1, 1] 1=true := by
  apply split_slice [1, 1, 1, 1, 1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤5 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p29_12_1_1_1_1_1_1
  · exact p29_12_1_1_1_1_1_2
  · exact p29_12_1_1_1_1_1_3
  · exact p29_12_1_1_1_1_1_4
  · exact p29_12_1_1_1_1_1_5

private theorem p29_12_1_1_1_1_2 : sliceOK 29 12 [1, 1, 1, 1, 2] 2=true := by decide +kernel

private theorem p29_12_1_1_1_1_3 : sliceOK 29 12 [1, 1, 1, 1, 3] 3=true := by decide +kernel

private theorem p29_12_1_1_1_1_4 : sliceOK 29 12 [1, 1, 1, 1, 4] 4=true := by decide +kernel

private theorem p29_12_1_1_1_1_5 : sliceOK 29 12 [1, 1, 1, 1, 5] 5=true := by decide +kernel

private theorem p29_12_1_1_1_1 : sliceOK 29 12 [1, 1, 1, 1] 1=true := by
  apply split_slice [1, 1, 1, 1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤5 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p29_12_1_1_1_1_1
  · exact p29_12_1_1_1_1_2
  · exact p29_12_1_1_1_1_3
  · exact p29_12_1_1_1_1_4
  · exact p29_12_1_1_1_1_5

private theorem p29_12_1_1_1_2 : sliceOK 29 12 [1, 1, 1, 2] 2=true := by decide +kernel

private theorem p29_12_1_1_1_3 : sliceOK 29 12 [1, 1, 1, 3] 3=true := by decide +kernel

private theorem p29_12_1_1_1_4 : sliceOK 29 12 [1, 1, 1, 4] 4=true := by decide +kernel

private theorem p29_12_1_1_1_5 : sliceOK 29 12 [1, 1, 1, 5] 5=true := by decide +kernel

private theorem p29_12_1_1_1 : sliceOK 29 12 [1, 1, 1] 1=true := by
  apply split_slice [1, 1, 1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤5 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p29_12_1_1_1_1
  · exact p29_12_1_1_1_2
  · exact p29_12_1_1_1_3
  · exact p29_12_1_1_1_4
  · exact p29_12_1_1_1_5

private theorem p29_12_1_1_2 : sliceOK 29 12 [1, 1, 2] 2=true := by decide +kernel

private theorem p29_12_1_1_3 : sliceOK 29 12 [1, 1, 3] 3=true := by decide +kernel

private theorem p29_12_1_1_4 : sliceOK 29 12 [1, 1, 4] 4=true := by decide +kernel

private theorem p29_12_1_1_5 : sliceOK 29 12 [1, 1, 5] 5=true := by decide +kernel

private theorem p29_12_1_1 : sliceOK 29 12 [1, 1] 1=true := by
  apply split_slice [1, 1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤5 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p29_12_1_1_1
  · exact p29_12_1_1_2
  · exact p29_12_1_1_3
  · exact p29_12_1_1_4
  · exact p29_12_1_1_5

private theorem p29_12_1_2 : sliceOK 29 12 [1, 2] 2=true := by decide +kernel

private theorem p29_12_1_3 : sliceOK 29 12 [1, 3] 3=true := by decide +kernel

private theorem p29_12_1_4 : sliceOK 29 12 [1, 4] 4=true := by decide +kernel

private theorem p29_12_1_5 : sliceOK 29 12 [1, 5] 5=true := by decide +kernel

theorem p29_12_1 : sliceOK 29 12 [1] 1=true := by
  apply split_slice [1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤5 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p29_12_1_1
  · exact p29_12_1_2
  · exact p29_12_1_3
  · exact p29_12_1_4
  · exact p29_12_1_5

private theorem p29_12_2_2 : sliceOK 29 12 [2, 2] 2=true := by decide +kernel

private theorem p29_12_2_3 : sliceOK 29 12 [2, 3] 3=true := by decide +kernel

private theorem p29_12_2_4 : sliceOK 29 12 [2, 4] 4=true := by decide +kernel

private theorem p29_12_2_5 : sliceOK 29 12 [2, 5] 5=true := by decide +kernel

theorem p29_12_2 : sliceOK 29 12 [2] 2=true := by
  apply split_slice [2] 2 (by decide)
  intro a lo hi
  change 2≤a at lo
  change a≤5 at hi
  have allowed : a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  rcases allowed with rfl|rfl|rfl|rfl
  · exact p29_12_2_2
  · exact p29_12_2_3
  · exact p29_12_2_4
  · exact p29_12_2_5

theorem p29_12_3 : sliceOK 29 12 [3] 3=true := by decide +kernel

theorem p29_12_4 : sliceOK 29 12 [4] 4=true := by decide +kernel

theorem p29_12_5 : sliceOK 29 12 [5] 5=true := by decide +kernel

end Erdos556External.C8LateProfiles
