module
import all C8LateProfileBase

namespace Erdos556External.C8LateProfiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem p28_24_0 : sliceOK 28 24 [0] 0=true := by decide +kernel

private theorem p28_24_1 : sliceOK 28 24 [1] 1=true := by decide +kernel

private theorem p28_24_2 : sliceOK 28 24 [2] 2=true := by decide +kernel

private theorem p28_24_3 : sliceOK 28 24 [3] 3=true := by decide +kernel

private theorem p28_24_4 : sliceOK 28 24 [4] 4=true := by decide +kernel

private theorem p28_24_5 : sliceOK 28 24 [5] 5=true := by decide +kernel

private theorem p28_24_6 : sliceOK 28 24 [6] 6=true := by decide +kernel

private theorem p28_24_7 : sliceOK 28 24 [7] 7=true := by decide +kernel

private theorem p28_24_8 : sliceOK 28 24 [8] 8=true := by decide +kernel

private theorem p28_24_9 : sliceOK 28 24 [9] 9=true := by decide +kernel

private theorem p28_24_10 : sliceOK 28 24 [10] 10=true := by decide +kernel

theorem whole28Rim24 : sliceOK 28 24 [] 0=true := by
  apply split_slice [] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤10 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p28_24_0
  · exact p28_24_1
  · exact p28_24_2
  · exact p28_24_3
  · exact p28_24_4
  · exact p28_24_5
  · exact p28_24_6
  · exact p28_24_7
  · exact p28_24_8
  · exact p28_24_9
  · exact p28_24_10

end Erdos556External.C8LateProfiles
