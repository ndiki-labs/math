module
import all C8LateProfileBase

namespace Erdos556External.C8LateProfiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem p28_23_0 : sliceOK 28 23 [0] 0=true := by decide +kernel

private theorem p28_23_1 : sliceOK 28 23 [1] 1=true := by decide +kernel

private theorem p28_23_2 : sliceOK 28 23 [2] 2=true := by decide +kernel

private theorem p28_23_3 : sliceOK 28 23 [3] 3=true := by decide +kernel

private theorem p28_23_4 : sliceOK 28 23 [4] 4=true := by decide +kernel

private theorem p28_23_5 : sliceOK 28 23 [5] 5=true := by decide +kernel

private theorem p28_23_6 : sliceOK 28 23 [6] 6=true := by decide +kernel

private theorem p28_23_7 : sliceOK 28 23 [7] 7=true := by decide +kernel

private theorem p28_23_8 : sliceOK 28 23 [8] 8=true := by decide +kernel

private theorem p28_23_9 : sliceOK 28 23 [9] 9=true := by decide +kernel

theorem whole28Rim23 : sliceOK 28 23 [] 0=true := by
  apply split_slice [] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤9 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p28_23_0
  · exact p28_23_1
  · exact p28_23_2
  · exact p28_23_3
  · exact p28_23_4
  · exact p28_23_5
  · exact p28_23_6
  · exact p28_23_7
  · exact p28_23_8
  · exact p28_23_9

end Erdos556External.C8LateProfiles
