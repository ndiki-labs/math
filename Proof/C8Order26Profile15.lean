module
import all C8Order26ProfileBase

namespace Erdos556External.C8Order26Profiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem p15_0_0_0_0_0 : sliceOK 15 [0,0,0,0,0] 0=true := by decide +kernel

private theorem p15_0_0_0_0_1 : sliceOK 15 [0,0,0,0,1] 1=true := by decide +kernel

private theorem p15_0_0_0_0_2 : sliceOK 15 [0,0,0,0,2] 2=true := by decide +kernel

private theorem p15_0_0_0_0_3 : sliceOK 15 [0,0,0,0,3] 3=true := by decide +kernel

private theorem p15_0_0_0_0_4 : sliceOK 15 [0,0,0,0,4] 4=true := by decide +kernel

private theorem p15_0_0_0_0_5 : sliceOK 15 [0,0,0,0,5] 5=true := by decide +kernel

private theorem p15_0_0_0_0_6 : sliceOK 15 [0,0,0,0,6] 6=true := by decide +kernel

private theorem p15_0_0_0_0 : sliceOK 15 [0,0,0,0] 0=true := by
  apply split_slice [0,0,0,0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤6 at hi
  have cases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p15_0_0_0_0_0
  · exact p15_0_0_0_0_1
  · exact p15_0_0_0_0_2
  · exact p15_0_0_0_0_3
  · exact p15_0_0_0_0_4
  · exact p15_0_0_0_0_5
  · exact p15_0_0_0_0_6

private theorem p15_0_0_0_1 : sliceOK 15 [0,0,0,1] 1=true := by decide +kernel

private theorem p15_0_0_0_2 : sliceOK 15 [0,0,0,2] 2=true := by decide +kernel

private theorem p15_0_0_0_3 : sliceOK 15 [0,0,0,3] 3=true := by decide +kernel

private theorem p15_0_0_0_4 : sliceOK 15 [0,0,0,4] 4=true := by decide +kernel

private theorem p15_0_0_0_5 : sliceOK 15 [0,0,0,5] 5=true := by decide +kernel

private theorem p15_0_0_0_6 : sliceOK 15 [0,0,0,6] 6=true := by decide +kernel

private theorem p15_0_0_0 : sliceOK 15 [0,0,0] 0=true := by
  apply split_slice [0,0,0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤6 at hi
  have cases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p15_0_0_0_0
  · exact p15_0_0_0_1
  · exact p15_0_0_0_2
  · exact p15_0_0_0_3
  · exact p15_0_0_0_4
  · exact p15_0_0_0_5
  · exact p15_0_0_0_6

private theorem p15_0_0_1 : sliceOK 15 [0,0,1] 1=true := by decide +kernel

private theorem p15_0_0_2 : sliceOK 15 [0,0,2] 2=true := by decide +kernel

private theorem p15_0_0_3 : sliceOK 15 [0,0,3] 3=true := by decide +kernel

private theorem p15_0_0_4 : sliceOK 15 [0,0,4] 4=true := by decide +kernel

private theorem p15_0_0_5 : sliceOK 15 [0,0,5] 5=true := by decide +kernel

private theorem p15_0_0_6 : sliceOK 15 [0,0,6] 6=true := by decide +kernel

private theorem p15_0_0 : sliceOK 15 [0,0] 0=true := by
  apply split_slice [0,0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤6 at hi
  have cases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p15_0_0_0
  · exact p15_0_0_1
  · exact p15_0_0_2
  · exact p15_0_0_3
  · exact p15_0_0_4
  · exact p15_0_0_5
  · exact p15_0_0_6

private theorem p15_0_1_1 : sliceOK 15 [0,1,1] 1=true := by decide +kernel

private theorem p15_0_1_2 : sliceOK 15 [0,1,2] 2=true := by decide +kernel

private theorem p15_0_1_3 : sliceOK 15 [0,1,3] 3=true := by decide +kernel

private theorem p15_0_1_4 : sliceOK 15 [0,1,4] 4=true := by decide +kernel

private theorem p15_0_1_5 : sliceOK 15 [0,1,5] 5=true := by decide +kernel

private theorem p15_0_1_6 : sliceOK 15 [0,1,6] 6=true := by decide +kernel

private theorem p15_0_1 : sliceOK 15 [0,1] 1=true := by
  apply split_slice [0,1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤6 at hi
  have cases : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p15_0_1_1
  · exact p15_0_1_2
  · exact p15_0_1_3
  · exact p15_0_1_4
  · exact p15_0_1_5
  · exact p15_0_1_6

private theorem p15_0_2 : sliceOK 15 [0,2] 2=true := by decide +kernel

private theorem p15_0_3 : sliceOK 15 [0,3] 3=true := by decide +kernel

private theorem p15_0_4 : sliceOK 15 [0,4] 4=true := by decide +kernel

private theorem p15_0_5 : sliceOK 15 [0,5] 5=true := by decide +kernel

private theorem p15_0_6 : sliceOK 15 [0,6] 6=true := by decide +kernel

private theorem p15_0 : sliceOK 15 [0] 0=true := by
  apply split_slice [0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤6 at hi
  have cases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p15_0_0
  · exact p15_0_1
  · exact p15_0_2
  · exact p15_0_3
  · exact p15_0_4
  · exact p15_0_5
  · exact p15_0_6

private theorem p15_1_1_1 : sliceOK 15 [1,1,1] 1=true := by decide +kernel

private theorem p15_1_1_2 : sliceOK 15 [1,1,2] 2=true := by decide +kernel

private theorem p15_1_1_3 : sliceOK 15 [1,1,3] 3=true := by decide +kernel

private theorem p15_1_1_4 : sliceOK 15 [1,1,4] 4=true := by decide +kernel

private theorem p15_1_1_5 : sliceOK 15 [1,1,5] 5=true := by decide +kernel

private theorem p15_1_1_6 : sliceOK 15 [1,1,6] 6=true := by decide +kernel

private theorem p15_1_1 : sliceOK 15 [1,1] 1=true := by
  apply split_slice [1,1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤6 at hi
  have cases : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p15_1_1_1
  · exact p15_1_1_2
  · exact p15_1_1_3
  · exact p15_1_1_4
  · exact p15_1_1_5
  · exact p15_1_1_6

private theorem p15_1_2 : sliceOK 15 [1,2] 2=true := by decide +kernel

private theorem p15_1_3 : sliceOK 15 [1,3] 3=true := by decide +kernel

private theorem p15_1_4 : sliceOK 15 [1,4] 4=true := by decide +kernel

private theorem p15_1_5 : sliceOK 15 [1,5] 5=true := by decide +kernel

private theorem p15_1_6 : sliceOK 15 [1,6] 6=true := by decide +kernel

private theorem p15_1 : sliceOK 15 [1] 1=true := by
  apply split_slice [1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤6 at hi
  have cases : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p15_1_1
  · exact p15_1_2
  · exact p15_1_3
  · exact p15_1_4
  · exact p15_1_5
  · exact p15_1_6

private theorem p15_2 : sliceOK 15 [2] 2=true := by decide +kernel

private theorem p15_3 : sliceOK 15 [3] 3=true := by decide +kernel

private theorem p15_4 : sliceOK 15 [4] 4=true := by decide +kernel

private theorem p15_5 : sliceOK 15 [5] 5=true := by decide +kernel

private theorem p15_6 : sliceOK 15 [6] 6=true := by decide +kernel

theorem whole15 : sliceOK 15 [] 0=true := by
  apply split_slice [] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤6 at hi
  have cases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p15_0
  · exact p15_1
  · exact p15_2
  · exact p15_3
  · exact p15_4
  · exact p15_5
  · exact p15_6

end Erdos556External.C8Order26Profiles
