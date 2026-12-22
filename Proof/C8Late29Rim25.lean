module
import all C8LateProfileBase

namespace Erdos556External.C8LateProfiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem p29_25_0 : sliceOK 29 25 [0] 0=true := by decide +kernel

private theorem p29_25_1 : sliceOK 29 25 [1] 1=true := by decide +kernel

private theorem p29_25_2 : sliceOK 29 25 [2] 2=true := by decide +kernel

private theorem p29_25_3 : sliceOK 29 25 [3] 3=true := by decide +kernel

private theorem p29_25_4 : sliceOK 29 25 [4] 4=true := by decide +kernel

private theorem p29_25_5 : sliceOK 29 25 [5] 5=true := by decide +kernel

private theorem p29_25_6 : sliceOK 29 25 [6] 6=true := by decide +kernel

private theorem p29_25_7 : sliceOK 29 25 [7] 7=true := by decide +kernel

private theorem p29_25_8 : sliceOK 29 25 [8] 8=true := by decide +kernel

private theorem p29_25_9 : sliceOK 29 25 [9] 9=true := by decide +kernel

private theorem p29_25_10 : sliceOK 29 25 [10] 10=true := by decide +kernel

theorem whole29Rim25 : sliceOK 29 25 [] 0=true := by
  apply split_slice [] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤10 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_25_0
  · exact p29_25_1
  · exact p29_25_2
  · exact p29_25_3
  · exact p29_25_4
  · exact p29_25_5
  · exact p29_25_6
  · exact p29_25_7
  · exact p29_25_8
  · exact p29_25_9
  · exact p29_25_10

end Erdos556External.C8LateProfiles
