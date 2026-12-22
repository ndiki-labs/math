module
import all C8Order27ProfileBase

namespace Erdos556External.C8Order27Profiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem p22_0_0 : sliceOK 22 [0, 0] 0=true := by decide +kernel

private theorem p22_0_1 : sliceOK 22 [0, 1] 1=true := by decide +kernel

private theorem p22_0_2 : sliceOK 22 [0, 2] 2=true := by decide +kernel

private theorem p22_0_3 : sliceOK 22 [0, 3] 3=true := by decide +kernel

private theorem p22_0_4 : sliceOK 22 [0, 4] 4=true := by decide +kernel

private theorem p22_0_5 : sliceOK 22 [0, 5] 5=true := by decide +kernel

private theorem p22_0_6 : sliceOK 22 [0, 6] 6=true := by decide +kernel

private theorem p22_0_7 : sliceOK 22 [0, 7] 7=true := by decide +kernel

private theorem p22_0_8 : sliceOK 22 [0, 8] 8=true := by decide +kernel

private theorem p22_0_9 : sliceOK 22 [0, 9] 9=true := by decide +kernel

private theorem p22_0 : sliceOK 22 [0] 0=true := by
  apply split_slice [0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤9 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p22_0_0
  · exact p22_0_1
  · exact p22_0_2
  · exact p22_0_3
  · exact p22_0_4
  · exact p22_0_5
  · exact p22_0_6
  · exact p22_0_7
  · exact p22_0_8
  · exact p22_0_9

private theorem p22_1 : sliceOK 22 [1] 1=true := by decide +kernel

private theorem p22_2 : sliceOK 22 [2] 2=true := by decide +kernel

private theorem p22_3 : sliceOK 22 [3] 3=true := by decide +kernel

private theorem p22_4 : sliceOK 22 [4] 4=true := by decide +kernel

private theorem p22_5 : sliceOK 22 [5] 5=true := by decide +kernel

private theorem p22_6 : sliceOK 22 [6] 6=true := by decide +kernel

private theorem p22_7 : sliceOK 22 [7] 7=true := by decide +kernel

private theorem p22_8 : sliceOK 22 [8] 8=true := by decide +kernel

private theorem p22_9 : sliceOK 22 [9] 9=true := by decide +kernel

theorem whole22 : sliceOK 22 [] 0=true := by
  apply split_slice [] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤9 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p22_0
  · exact p22_1
  · exact p22_2
  · exact p22_3
  · exact p22_4
  · exact p22_5
  · exact p22_6
  · exact p22_7
  · exact p22_8
  · exact p22_9

end Erdos556External.C8Order27Profiles
