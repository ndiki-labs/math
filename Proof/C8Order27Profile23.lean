module
import all C8Order27ProfileBase

namespace Erdos556External.C8Order27Profiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem p23_0 : sliceOK 23 [0] 0=true := by decide +kernel

private theorem p23_1 : sliceOK 23 [1] 1=true := by decide +kernel

private theorem p23_2 : sliceOK 23 [2] 2=true := by decide +kernel

private theorem p23_3 : sliceOK 23 [3] 3=true := by decide +kernel

private theorem p23_4 : sliceOK 23 [4] 4=true := by decide +kernel

private theorem p23_5 : sliceOK 23 [5] 5=true := by decide +kernel

private theorem p23_6 : sliceOK 23 [6] 6=true := by decide +kernel

private theorem p23_7 : sliceOK 23 [7] 7=true := by decide +kernel

private theorem p23_8 : sliceOK 23 [8] 8=true := by decide +kernel

private theorem p23_9 : sliceOK 23 [9] 9=true := by decide +kernel

theorem whole23 : sliceOK 23 [] 0=true := by
  apply split_slice [] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤9 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p23_0
  · exact p23_1
  · exact p23_2
  · exact p23_3
  · exact p23_4
  · exact p23_5
  · exact p23_6
  · exact p23_7
  · exact p23_8
  · exact p23_9

end Erdos556External.C8Order27Profiles
