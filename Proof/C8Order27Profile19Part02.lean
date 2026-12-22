module
import all C8Order27ProfileBase

namespace Erdos556External.C8Order27Profiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem p19_1_1_1_1 : sliceOK 19 [1, 1, 1, 1] 1=true := by decide +kernel

private theorem p19_1_1_1_2 : sliceOK 19 [1, 1, 1, 2] 2=true := by decide +kernel

private theorem p19_1_1_1_3 : sliceOK 19 [1, 1, 1, 3] 3=true := by decide +kernel

private theorem p19_1_1_1_4 : sliceOK 19 [1, 1, 1, 4] 4=true := by decide +kernel

private theorem p19_1_1_1_5 : sliceOK 19 [1, 1, 1, 5] 5=true := by decide +kernel

private theorem p19_1_1_1_6 : sliceOK 19 [1, 1, 1, 6] 6=true := by decide +kernel

private theorem p19_1_1_1_7 : sliceOK 19 [1, 1, 1, 7] 7=true := by decide +kernel

private theorem p19_1_1_1_8 : sliceOK 19 [1, 1, 1, 8] 8=true := by decide +kernel

private theorem p19_1_1_1 : sliceOK 19 [1, 1, 1] 1=true := by
  apply split_slice [1, 1, 1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤8 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p19_1_1_1_1
  · exact p19_1_1_1_2
  · exact p19_1_1_1_3
  · exact p19_1_1_1_4
  · exact p19_1_1_1_5
  · exact p19_1_1_1_6
  · exact p19_1_1_1_7
  · exact p19_1_1_1_8

private theorem p19_1_1_2 : sliceOK 19 [1, 1, 2] 2=true := by decide +kernel

private theorem p19_1_1_3 : sliceOK 19 [1, 1, 3] 3=true := by decide +kernel

private theorem p19_1_1_4 : sliceOK 19 [1, 1, 4] 4=true := by decide +kernel

private theorem p19_1_1_5 : sliceOK 19 [1, 1, 5] 5=true := by decide +kernel

private theorem p19_1_1_6 : sliceOK 19 [1, 1, 6] 6=true := by decide +kernel

private theorem p19_1_1_7 : sliceOK 19 [1, 1, 7] 7=true := by decide +kernel

private theorem p19_1_1_8 : sliceOK 19 [1, 1, 8] 8=true := by decide +kernel

private theorem p19_1_1 : sliceOK 19 [1, 1] 1=true := by
  apply split_slice [1, 1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤8 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p19_1_1_1
  · exact p19_1_1_2
  · exact p19_1_1_3
  · exact p19_1_1_4
  · exact p19_1_1_5
  · exact p19_1_1_6
  · exact p19_1_1_7
  · exact p19_1_1_8

private theorem p19_1_2_2 : sliceOK 19 [1, 2, 2] 2=true := by decide +kernel

private theorem p19_1_2_3 : sliceOK 19 [1, 2, 3] 3=true := by decide +kernel

private theorem p19_1_2_4 : sliceOK 19 [1, 2, 4] 4=true := by decide +kernel

private theorem p19_1_2_5 : sliceOK 19 [1, 2, 5] 5=true := by decide +kernel

private theorem p19_1_2_6 : sliceOK 19 [1, 2, 6] 6=true := by decide +kernel

private theorem p19_1_2_7 : sliceOK 19 [1, 2, 7] 7=true := by decide +kernel

private theorem p19_1_2_8 : sliceOK 19 [1, 2, 8] 8=true := by decide +kernel

private theorem p19_1_2 : sliceOK 19 [1, 2] 2=true := by
  apply split_slice [1, 2] 2 (by decide)
  intro a lo hi
  change 2≤a at lo
  change a≤8 at hi
  have allowed : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p19_1_2_2
  · exact p19_1_2_3
  · exact p19_1_2_4
  · exact p19_1_2_5
  · exact p19_1_2_6
  · exact p19_1_2_7
  · exact p19_1_2_8

private theorem p19_1_3 : sliceOK 19 [1, 3] 3=true := by decide +kernel

private theorem p19_1_4 : sliceOK 19 [1, 4] 4=true := by decide +kernel

private theorem p19_1_5 : sliceOK 19 [1, 5] 5=true := by decide +kernel

private theorem p19_1_6 : sliceOK 19 [1, 6] 6=true := by decide +kernel

private theorem p19_1_7 : sliceOK 19 [1, 7] 7=true := by decide +kernel

private theorem p19_1_8 : sliceOK 19 [1, 8] 8=true := by decide +kernel

theorem p19_1 : sliceOK 19 [1] 1=true := by
  apply split_slice [1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤8 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p19_1_1
  · exact p19_1_2
  · exact p19_1_3
  · exact p19_1_4
  · exact p19_1_5
  · exact p19_1_6
  · exact p19_1_7
  · exact p19_1_8

private theorem p19_2_2_2 : sliceOK 19 [2, 2, 2] 2=true := by decide +kernel

private theorem p19_2_2_3 : sliceOK 19 [2, 2, 3] 3=true := by decide +kernel

private theorem p19_2_2_4 : sliceOK 19 [2, 2, 4] 4=true := by decide +kernel

private theorem p19_2_2_5 : sliceOK 19 [2, 2, 5] 5=true := by decide +kernel

private theorem p19_2_2_6 : sliceOK 19 [2, 2, 6] 6=true := by decide +kernel

private theorem p19_2_2_7 : sliceOK 19 [2, 2, 7] 7=true := by decide +kernel

private theorem p19_2_2_8 : sliceOK 19 [2, 2, 8] 8=true := by decide +kernel

private theorem p19_2_2 : sliceOK 19 [2, 2] 2=true := by
  apply split_slice [2, 2] 2 (by decide)
  intro a lo hi
  change 2≤a at lo
  change a≤8 at hi
  have allowed : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p19_2_2_2
  · exact p19_2_2_3
  · exact p19_2_2_4
  · exact p19_2_2_5
  · exact p19_2_2_6
  · exact p19_2_2_7
  · exact p19_2_2_8

private theorem p19_2_3 : sliceOK 19 [2, 3] 3=true := by decide +kernel

private theorem p19_2_4 : sliceOK 19 [2, 4] 4=true := by decide +kernel

private theorem p19_2_5 : sliceOK 19 [2, 5] 5=true := by decide +kernel

private theorem p19_2_6 : sliceOK 19 [2, 6] 6=true := by decide +kernel

private theorem p19_2_7 : sliceOK 19 [2, 7] 7=true := by decide +kernel

private theorem p19_2_8 : sliceOK 19 [2, 8] 8=true := by decide +kernel

theorem p19_2 : sliceOK 19 [2] 2=true := by
  apply split_slice [2] 2 (by decide)
  intro a lo hi
  change 2≤a at lo
  change a≤8 at hi
  have allowed : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p19_2_2
  · exact p19_2_3
  · exact p19_2_4
  · exact p19_2_5
  · exact p19_2_6
  · exact p19_2_7
  · exact p19_2_8

private theorem p19_3_3 : sliceOK 19 [3, 3] 3=true := by decide +kernel

private theorem p19_3_4 : sliceOK 19 [3, 4] 4=true := by decide +kernel

private theorem p19_3_5 : sliceOK 19 [3, 5] 5=true := by decide +kernel

private theorem p19_3_6 : sliceOK 19 [3, 6] 6=true := by decide +kernel

private theorem p19_3_7 : sliceOK 19 [3, 7] 7=true := by decide +kernel

private theorem p19_3_8 : sliceOK 19 [3, 8] 8=true := by decide +kernel

theorem p19_3 : sliceOK 19 [3] 3=true := by
  apply split_slice [3] 3 (by decide)
  intro a lo hi
  change 3≤a at lo
  change a≤8 at hi
  have allowed : a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p19_3_3
  · exact p19_3_4
  · exact p19_3_5
  · exact p19_3_6
  · exact p19_3_7
  · exact p19_3_8

theorem p19_4 : sliceOK 19 [4] 4=true := by decide +kernel

theorem p19_5 : sliceOK 19 [5] 5=true := by decide +kernel

theorem p19_6 : sliceOK 19 [6] 6=true := by decide +kernel

theorem p19_7 : sliceOK 19 [7] 7=true := by decide +kernel

theorem p19_8 : sliceOK 19 [8] 8=true := by decide +kernel

end Erdos556External.C8Order27Profiles
