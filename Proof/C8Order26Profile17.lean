module
import all C8Order26ProfileBase

namespace Erdos556External.C8Order26Profiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem p17_0_0_0_0 : sliceOK 17 [0,0,0,0] 0=true := by decide +kernel

private theorem p17_0_0_0_1 : sliceOK 17 [0,0,0,1] 1=true := by decide +kernel

private theorem p17_0_0_0_2 : sliceOK 17 [0,0,0,2] 2=true := by decide +kernel

private theorem p17_0_0_0_3 : sliceOK 17 [0,0,0,3] 3=true := by decide +kernel

private theorem p17_0_0_0_4 : sliceOK 17 [0,0,0,4] 4=true := by decide +kernel

private theorem p17_0_0_0_5 : sliceOK 17 [0,0,0,5] 5=true := by decide +kernel

private theorem p17_0_0_0_6 : sliceOK 17 [0,0,0,6] 6=true := by decide +kernel

private theorem p17_0_0_0_7 : sliceOK 17 [0,0,0,7] 7=true := by decide +kernel

private theorem p17_0_0_0 : sliceOK 17 [0,0,0] 0=true := by
  apply split_slice [0,0,0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤7 at hi
  have cases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p17_0_0_0_0
  · exact p17_0_0_0_1
  · exact p17_0_0_0_2
  · exact p17_0_0_0_3
  · exact p17_0_0_0_4
  · exact p17_0_0_0_5
  · exact p17_0_0_0_6
  · exact p17_0_0_0_7

private theorem p17_0_0_1 : sliceOK 17 [0,0,1] 1=true := by decide +kernel

private theorem p17_0_0_2 : sliceOK 17 [0,0,2] 2=true := by decide +kernel

private theorem p17_0_0_3 : sliceOK 17 [0,0,3] 3=true := by decide +kernel

private theorem p17_0_0_4 : sliceOK 17 [0,0,4] 4=true := by decide +kernel

private theorem p17_0_0_5 : sliceOK 17 [0,0,5] 5=true := by decide +kernel

private theorem p17_0_0_6 : sliceOK 17 [0,0,6] 6=true := by decide +kernel

private theorem p17_0_0_7 : sliceOK 17 [0,0,7] 7=true := by decide +kernel

private theorem p17_0_0 : sliceOK 17 [0,0] 0=true := by
  apply split_slice [0,0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤7 at hi
  have cases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p17_0_0_0
  · exact p17_0_0_1
  · exact p17_0_0_2
  · exact p17_0_0_3
  · exact p17_0_0_4
  · exact p17_0_0_5
  · exact p17_0_0_6
  · exact p17_0_0_7

private theorem p17_0_1_1 : sliceOK 17 [0,1,1] 1=true := by decide +kernel

private theorem p17_0_1_2 : sliceOK 17 [0,1,2] 2=true := by decide +kernel

private theorem p17_0_1_3 : sliceOK 17 [0,1,3] 3=true := by decide +kernel

private theorem p17_0_1_4 : sliceOK 17 [0,1,4] 4=true := by decide +kernel

private theorem p17_0_1_5 : sliceOK 17 [0,1,5] 5=true := by decide +kernel

private theorem p17_0_1_6 : sliceOK 17 [0,1,6] 6=true := by decide +kernel

private theorem p17_0_1_7 : sliceOK 17 [0,1,7] 7=true := by decide +kernel

private theorem p17_0_1 : sliceOK 17 [0,1] 1=true := by
  apply split_slice [0,1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤7 at hi
  have cases : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p17_0_1_1
  · exact p17_0_1_2
  · exact p17_0_1_3
  · exact p17_0_1_4
  · exact p17_0_1_5
  · exact p17_0_1_6
  · exact p17_0_1_7

private theorem p17_0_2 : sliceOK 17 [0,2] 2=true := by decide +kernel

private theorem p17_0_3 : sliceOK 17 [0,3] 3=true := by decide +kernel

private theorem p17_0_4 : sliceOK 17 [0,4] 4=true := by decide +kernel

private theorem p17_0_5 : sliceOK 17 [0,5] 5=true := by decide +kernel

private theorem p17_0_6 : sliceOK 17 [0,6] 6=true := by decide +kernel

private theorem p17_0_7 : sliceOK 17 [0,7] 7=true := by decide +kernel

private theorem p17_0 : sliceOK 17 [0] 0=true := by
  apply split_slice [0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤7 at hi
  have cases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p17_0_0
  · exact p17_0_1
  · exact p17_0_2
  · exact p17_0_3
  · exact p17_0_4
  · exact p17_0_5
  · exact p17_0_6
  · exact p17_0_7

private theorem p17_1_1_1 : sliceOK 17 [1,1,1] 1=true := by decide +kernel

private theorem p17_1_1_2 : sliceOK 17 [1,1,2] 2=true := by decide +kernel

private theorem p17_1_1_3 : sliceOK 17 [1,1,3] 3=true := by decide +kernel

private theorem p17_1_1_4 : sliceOK 17 [1,1,4] 4=true := by decide +kernel

private theorem p17_1_1_5 : sliceOK 17 [1,1,5] 5=true := by decide +kernel

private theorem p17_1_1_6 : sliceOK 17 [1,1,6] 6=true := by decide +kernel

private theorem p17_1_1_7 : sliceOK 17 [1,1,7] 7=true := by decide +kernel

private theorem p17_1_1 : sliceOK 17 [1,1] 1=true := by
  apply split_slice [1,1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤7 at hi
  have cases : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p17_1_1_1
  · exact p17_1_1_2
  · exact p17_1_1_3
  · exact p17_1_1_4
  · exact p17_1_1_5
  · exact p17_1_1_6
  · exact p17_1_1_7

private theorem p17_1_2 : sliceOK 17 [1,2] 2=true := by decide +kernel

private theorem p17_1_3 : sliceOK 17 [1,3] 3=true := by decide +kernel

private theorem p17_1_4 : sliceOK 17 [1,4] 4=true := by decide +kernel

private theorem p17_1_5 : sliceOK 17 [1,5] 5=true := by decide +kernel

private theorem p17_1_6 : sliceOK 17 [1,6] 6=true := by decide +kernel

private theorem p17_1_7 : sliceOK 17 [1,7] 7=true := by decide +kernel

private theorem p17_1 : sliceOK 17 [1] 1=true := by
  apply split_slice [1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤7 at hi
  have cases : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p17_1_1
  · exact p17_1_2
  · exact p17_1_3
  · exact p17_1_4
  · exact p17_1_5
  · exact p17_1_6
  · exact p17_1_7

private theorem p17_2 : sliceOK 17 [2] 2=true := by decide +kernel

private theorem p17_3 : sliceOK 17 [3] 3=true := by decide +kernel

private theorem p17_4 : sliceOK 17 [4] 4=true := by decide +kernel

private theorem p17_5 : sliceOK 17 [5] 5=true := by decide +kernel

private theorem p17_6 : sliceOK 17 [6] 6=true := by decide +kernel

private theorem p17_7 : sliceOK 17 [7] 7=true := by decide +kernel

theorem whole17 : sliceOK 17 [] 0=true := by
  apply split_slice [] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤7 at hi
  have cases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p17_0
  · exact p17_1
  · exact p17_2
  · exact p17_3
  · exact p17_4
  · exact p17_5
  · exact p17_6
  · exact p17_7

end Erdos556External.C8Order26Profiles
