module
import all C8LateProfileBase

namespace Erdos556External.C8LateProfiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem p29_13_0_0_0_0_0_0_0 : sliceOK 29 13 [0, 0, 0, 0, 0, 0, 0] 0=true := by decide +kernel

private theorem p29_13_0_0_0_0_0_0_1 : sliceOK 29 13 [0, 0, 0, 0, 0, 0, 1] 1=true := by decide +kernel

private theorem p29_13_0_0_0_0_0_0_2 : sliceOK 29 13 [0, 0, 0, 0, 0, 0, 2] 2=true := by decide +kernel

private theorem p29_13_0_0_0_0_0_0_3 : sliceOK 29 13 [0, 0, 0, 0, 0, 0, 3] 3=true := by decide +kernel

private theorem p29_13_0_0_0_0_0_0_4 : sliceOK 29 13 [0, 0, 0, 0, 0, 0, 4] 4=true := by decide +kernel

private theorem p29_13_0_0_0_0_0_0 : sliceOK 29 13 [0, 0, 0, 0, 0, 0] 0=true := by
  apply split_slice [0, 0, 0, 0, 0, 0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤4 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p29_13_0_0_0_0_0_0_0
  · exact p29_13_0_0_0_0_0_0_1
  · exact p29_13_0_0_0_0_0_0_2
  · exact p29_13_0_0_0_0_0_0_3
  · exact p29_13_0_0_0_0_0_0_4

private theorem p29_13_0_0_0_0_0_1 : sliceOK 29 13 [0, 0, 0, 0, 0, 1] 1=true := by decide +kernel

private theorem p29_13_0_0_0_0_0_2 : sliceOK 29 13 [0, 0, 0, 0, 0, 2] 2=true := by decide +kernel

private theorem p29_13_0_0_0_0_0_3 : sliceOK 29 13 [0, 0, 0, 0, 0, 3] 3=true := by decide +kernel

private theorem p29_13_0_0_0_0_0_4 : sliceOK 29 13 [0, 0, 0, 0, 0, 4] 4=true := by decide +kernel

private theorem p29_13_0_0_0_0_0 : sliceOK 29 13 [0, 0, 0, 0, 0] 0=true := by
  apply split_slice [0, 0, 0, 0, 0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤4 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p29_13_0_0_0_0_0_0
  · exact p29_13_0_0_0_0_0_1
  · exact p29_13_0_0_0_0_0_2
  · exact p29_13_0_0_0_0_0_3
  · exact p29_13_0_0_0_0_0_4

private theorem p29_13_0_0_0_0_1 : sliceOK 29 13 [0, 0, 0, 0, 1] 1=true := by decide +kernel

private theorem p29_13_0_0_0_0_2 : sliceOK 29 13 [0, 0, 0, 0, 2] 2=true := by decide +kernel

private theorem p29_13_0_0_0_0_3 : sliceOK 29 13 [0, 0, 0, 0, 3] 3=true := by decide +kernel

private theorem p29_13_0_0_0_0_4 : sliceOK 29 13 [0, 0, 0, 0, 4] 4=true := by decide +kernel

private theorem p29_13_0_0_0_0 : sliceOK 29 13 [0, 0, 0, 0] 0=true := by
  apply split_slice [0, 0, 0, 0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤4 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p29_13_0_0_0_0_0
  · exact p29_13_0_0_0_0_1
  · exact p29_13_0_0_0_0_2
  · exact p29_13_0_0_0_0_3
  · exact p29_13_0_0_0_0_4

private theorem p29_13_0_0_0_1 : sliceOK 29 13 [0, 0, 0, 1] 1=true := by decide +kernel

private theorem p29_13_0_0_0_2 : sliceOK 29 13 [0, 0, 0, 2] 2=true := by decide +kernel

private theorem p29_13_0_0_0_3 : sliceOK 29 13 [0, 0, 0, 3] 3=true := by decide +kernel

private theorem p29_13_0_0_0_4 : sliceOK 29 13 [0, 0, 0, 4] 4=true := by decide +kernel

private theorem p29_13_0_0_0 : sliceOK 29 13 [0, 0, 0] 0=true := by
  apply split_slice [0, 0, 0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤4 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p29_13_0_0_0_0
  · exact p29_13_0_0_0_1
  · exact p29_13_0_0_0_2
  · exact p29_13_0_0_0_3
  · exact p29_13_0_0_0_4

private theorem p29_13_0_0_1 : sliceOK 29 13 [0, 0, 1] 1=true := by decide +kernel

private theorem p29_13_0_0_2 : sliceOK 29 13 [0, 0, 2] 2=true := by decide +kernel

private theorem p29_13_0_0_3 : sliceOK 29 13 [0, 0, 3] 3=true := by decide +kernel

private theorem p29_13_0_0_4 : sliceOK 29 13 [0, 0, 4] 4=true := by decide +kernel

private theorem p29_13_0_0 : sliceOK 29 13 [0, 0] 0=true := by
  apply split_slice [0, 0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤4 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p29_13_0_0_0
  · exact p29_13_0_0_1
  · exact p29_13_0_0_2
  · exact p29_13_0_0_3
  · exact p29_13_0_0_4

private theorem p29_13_0_1 : sliceOK 29 13 [0, 1] 1=true := by decide +kernel

private theorem p29_13_0_2 : sliceOK 29 13 [0, 2] 2=true := by decide +kernel

private theorem p29_13_0_3 : sliceOK 29 13 [0, 3] 3=true := by decide +kernel

private theorem p29_13_0_4 : sliceOK 29 13 [0, 4] 4=true := by decide +kernel

private theorem p29_13_0 : sliceOK 29 13 [0] 0=true := by
  apply split_slice [0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤4 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p29_13_0_0
  · exact p29_13_0_1
  · exact p29_13_0_2
  · exact p29_13_0_3
  · exact p29_13_0_4

private theorem p29_13_1 : sliceOK 29 13 [1] 1=true := by decide +kernel

private theorem p29_13_2 : sliceOK 29 13 [2] 2=true := by decide +kernel

private theorem p29_13_3 : sliceOK 29 13 [3] 3=true := by decide +kernel

private theorem p29_13_4 : sliceOK 29 13 [4] 4=true := by decide +kernel

theorem whole29Rim13 : sliceOK 29 13 [] 0=true := by
  apply split_slice [] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤4 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p29_13_0
  · exact p29_13_1
  · exact p29_13_2
  · exact p29_13_3
  · exact p29_13_4

end Erdos556External.C8LateProfiles
