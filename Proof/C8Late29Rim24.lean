module
import all C8LateProfileBase

namespace Erdos556External.C8LateProfiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem p29_24_0_0 : sliceOK 29 24 [0, 0] 0=true := by decide +kernel

private theorem p29_24_0_1 : sliceOK 29 24 [0, 1] 1=true := by decide +kernel

private theorem p29_24_0_2 : sliceOK 29 24 [0, 2] 2=true := by decide +kernel

private theorem p29_24_0_3 : sliceOK 29 24 [0, 3] 3=true := by decide +kernel

private theorem p29_24_0_4 : sliceOK 29 24 [0, 4] 4=true := by decide +kernel

private theorem p29_24_0_5 : sliceOK 29 24 [0, 5] 5=true := by decide +kernel

private theorem p29_24_0_6 : sliceOK 29 24 [0, 6] 6=true := by decide +kernel

private theorem p29_24_0_7 : sliceOK 29 24 [0, 7] 7=true := by decide +kernel

private theorem p29_24_0_8 : sliceOK 29 24 [0, 8] 8=true := by decide +kernel

private theorem p29_24_0_9 : sliceOK 29 24 [0, 9] 9=true := by decide +kernel

private theorem p29_24_0_10 : sliceOK 29 24 [0, 10] 10=true := by decide +kernel

private theorem p29_24_0 : sliceOK 29 24 [0] 0=true := by
  apply split_slice [0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤10 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_24_0_0
  · exact p29_24_0_1
  · exact p29_24_0_2
  · exact p29_24_0_3
  · exact p29_24_0_4
  · exact p29_24_0_5
  · exact p29_24_0_6
  · exact p29_24_0_7
  · exact p29_24_0_8
  · exact p29_24_0_9
  · exact p29_24_0_10

private theorem p29_24_1 : sliceOK 29 24 [1] 1=true := by decide +kernel

private theorem p29_24_2 : sliceOK 29 24 [2] 2=true := by decide +kernel

private theorem p29_24_3 : sliceOK 29 24 [3] 3=true := by decide +kernel

private theorem p29_24_4 : sliceOK 29 24 [4] 4=true := by decide +kernel

private theorem p29_24_5 : sliceOK 29 24 [5] 5=true := by decide +kernel

private theorem p29_24_6 : sliceOK 29 24 [6] 6=true := by decide +kernel

private theorem p29_24_7 : sliceOK 29 24 [7] 7=true := by decide +kernel

private theorem p29_24_8 : sliceOK 29 24 [8] 8=true := by decide +kernel

private theorem p29_24_9 : sliceOK 29 24 [9] 9=true := by decide +kernel

private theorem p29_24_10 : sliceOK 29 24 [10] 10=true := by decide +kernel

theorem whole29Rim24 : sliceOK 29 24 [] 0=true := by
  apply split_slice [] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤10 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_24_0
  · exact p29_24_1
  · exact p29_24_2
  · exact p29_24_3
  · exact p29_24_4
  · exact p29_24_5
  · exact p29_24_6
  · exact p29_24_7
  · exact p29_24_8
  · exact p29_24_9
  · exact p29_24_10

end Erdos556External.C8LateProfiles
