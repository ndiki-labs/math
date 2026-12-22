module
import all C8Order27ProfileBase

namespace Erdos556External.C8Order27Profiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem p21_0_0_0 : sliceOK 21 [0, 0, 0] 0=true := by decide +kernel

private theorem p21_0_0_1 : sliceOK 21 [0, 0, 1] 1=true := by decide +kernel

private theorem p21_0_0_2 : sliceOK 21 [0, 0, 2] 2=true := by decide +kernel

private theorem p21_0_0_3 : sliceOK 21 [0, 0, 3] 3=true := by decide +kernel

private theorem p21_0_0_4 : sliceOK 21 [0, 0, 4] 4=true := by decide +kernel

private theorem p21_0_0_5 : sliceOK 21 [0, 0, 5] 5=true := by decide +kernel

private theorem p21_0_0_6 : sliceOK 21 [0, 0, 6] 6=true := by decide +kernel

private theorem p21_0_0_7 : sliceOK 21 [0, 0, 7] 7=true := by decide +kernel

private theorem p21_0_0_8 : sliceOK 21 [0, 0, 8] 8=true := by decide +kernel

private theorem p21_0_0_9 : sliceOK 21 [0, 0, 9] 9=true := by decide +kernel

private theorem p21_0_0 : sliceOK 21 [0, 0] 0=true := by
  apply split_slice [0, 0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤9 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p21_0_0_0
  · exact p21_0_0_1
  · exact p21_0_0_2
  · exact p21_0_0_3
  · exact p21_0_0_4
  · exact p21_0_0_5
  · exact p21_0_0_6
  · exact p21_0_0_7
  · exact p21_0_0_8
  · exact p21_0_0_9

private theorem p21_0_1 : sliceOK 21 [0, 1] 1=true := by decide +kernel

private theorem p21_0_2 : sliceOK 21 [0, 2] 2=true := by decide +kernel

private theorem p21_0_3 : sliceOK 21 [0, 3] 3=true := by decide +kernel

private theorem p21_0_4 : sliceOK 21 [0, 4] 4=true := by decide +kernel

private theorem p21_0_5 : sliceOK 21 [0, 5] 5=true := by decide +kernel

private theorem p21_0_6 : sliceOK 21 [0, 6] 6=true := by decide +kernel

private theorem p21_0_7 : sliceOK 21 [0, 7] 7=true := by decide +kernel

private theorem p21_0_8 : sliceOK 21 [0, 8] 8=true := by decide +kernel

private theorem p21_0_9 : sliceOK 21 [0, 9] 9=true := by decide +kernel

private theorem p21_0 : sliceOK 21 [0] 0=true := by
  apply split_slice [0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤9 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p21_0_0
  · exact p21_0_1
  · exact p21_0_2
  · exact p21_0_3
  · exact p21_0_4
  · exact p21_0_5
  · exact p21_0_6
  · exact p21_0_7
  · exact p21_0_8
  · exact p21_0_9

private theorem p21_1_1 : sliceOK 21 [1, 1] 1=true := by decide +kernel

private theorem p21_1_2 : sliceOK 21 [1, 2] 2=true := by decide +kernel

private theorem p21_1_3 : sliceOK 21 [1, 3] 3=true := by decide +kernel

private theorem p21_1_4 : sliceOK 21 [1, 4] 4=true := by decide +kernel

private theorem p21_1_5 : sliceOK 21 [1, 5] 5=true := by decide +kernel

private theorem p21_1_6 : sliceOK 21 [1, 6] 6=true := by decide +kernel

private theorem p21_1_7 : sliceOK 21 [1, 7] 7=true := by decide +kernel

private theorem p21_1_8 : sliceOK 21 [1, 8] 8=true := by decide +kernel

private theorem p21_1_9 : sliceOK 21 [1, 9] 9=true := by decide +kernel

private theorem p21_1 : sliceOK 21 [1] 1=true := by
  apply split_slice [1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤9 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p21_1_1
  · exact p21_1_2
  · exact p21_1_3
  · exact p21_1_4
  · exact p21_1_5
  · exact p21_1_6
  · exact p21_1_7
  · exact p21_1_8
  · exact p21_1_9

private theorem p21_2_2 : sliceOK 21 [2, 2] 2=true := by decide +kernel

private theorem p21_2_3 : sliceOK 21 [2, 3] 3=true := by decide +kernel

private theorem p21_2_4 : sliceOK 21 [2, 4] 4=true := by decide +kernel

private theorem p21_2_5 : sliceOK 21 [2, 5] 5=true := by decide +kernel

private theorem p21_2_6 : sliceOK 21 [2, 6] 6=true := by decide +kernel

private theorem p21_2_7 : sliceOK 21 [2, 7] 7=true := by decide +kernel

private theorem p21_2_8 : sliceOK 21 [2, 8] 8=true := by decide +kernel

private theorem p21_2_9 : sliceOK 21 [2, 9] 9=true := by decide +kernel

private theorem p21_2 : sliceOK 21 [2] 2=true := by
  apply split_slice [2] 2 (by decide)
  intro a lo hi
  change 2≤a at lo
  change a≤9 at hi
  have allowed : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p21_2_2
  · exact p21_2_3
  · exact p21_2_4
  · exact p21_2_5
  · exact p21_2_6
  · exact p21_2_7
  · exact p21_2_8
  · exact p21_2_9

private theorem p21_3 : sliceOK 21 [3] 3=true := by decide +kernel

private theorem p21_4 : sliceOK 21 [4] 4=true := by decide +kernel

private theorem p21_5 : sliceOK 21 [5] 5=true := by decide +kernel

private theorem p21_6 : sliceOK 21 [6] 6=true := by decide +kernel

private theorem p21_7 : sliceOK 21 [7] 7=true := by decide +kernel

private theorem p21_8 : sliceOK 21 [8] 8=true := by decide +kernel

private theorem p21_9 : sliceOK 21 [9] 9=true := by decide +kernel

theorem whole21 : sliceOK 21 [] 0=true := by
  apply split_slice [] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤9 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p21_0
  · exact p21_1
  · exact p21_2
  · exact p21_3
  · exact p21_4
  · exact p21_5
  · exact p21_6
  · exact p21_7
  · exact p21_8
  · exact p21_9

end Erdos556External.C8Order27Profiles
