module
import all C8Order27ProfileBase

namespace Erdos556External.C8Order27Profiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem p19_0_0_0_0 : sliceOK 19 [0, 0, 0, 0] 0=true := by decide +kernel

private theorem p19_0_0_0_1 : sliceOK 19 [0, 0, 0, 1] 1=true := by decide +kernel

private theorem p19_0_0_0_2 : sliceOK 19 [0, 0, 0, 2] 2=true := by decide +kernel

private theorem p19_0_0_0_3 : sliceOK 19 [0, 0, 0, 3] 3=true := by decide +kernel

private theorem p19_0_0_0_4 : sliceOK 19 [0, 0, 0, 4] 4=true := by decide +kernel

private theorem p19_0_0_0_5 : sliceOK 19 [0, 0, 0, 5] 5=true := by decide +kernel

private theorem p19_0_0_0_6 : sliceOK 19 [0, 0, 0, 6] 6=true := by decide +kernel

private theorem p19_0_0_0_7 : sliceOK 19 [0, 0, 0, 7] 7=true := by decide +kernel

private theorem p19_0_0_0_8 : sliceOK 19 [0, 0, 0, 8] 8=true := by decide +kernel

private theorem p19_0_0_0 : sliceOK 19 [0, 0, 0] 0=true := by
  apply split_slice [0, 0, 0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤8 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p19_0_0_0_0
  · exact p19_0_0_0_1
  · exact p19_0_0_0_2
  · exact p19_0_0_0_3
  · exact p19_0_0_0_4
  · exact p19_0_0_0_5
  · exact p19_0_0_0_6
  · exact p19_0_0_0_7
  · exact p19_0_0_0_8

private theorem p19_0_0_1_1 : sliceOK 19 [0, 0, 1, 1] 1=true := by decide +kernel

private theorem p19_0_0_1_2 : sliceOK 19 [0, 0, 1, 2] 2=true := by decide +kernel

private theorem p19_0_0_1_3 : sliceOK 19 [0, 0, 1, 3] 3=true := by decide +kernel

private theorem p19_0_0_1_4 : sliceOK 19 [0, 0, 1, 4] 4=true := by decide +kernel

private theorem p19_0_0_1_5 : sliceOK 19 [0, 0, 1, 5] 5=true := by decide +kernel

private theorem p19_0_0_1_6 : sliceOK 19 [0, 0, 1, 6] 6=true := by decide +kernel

private theorem p19_0_0_1_7 : sliceOK 19 [0, 0, 1, 7] 7=true := by decide +kernel

private theorem p19_0_0_1_8 : sliceOK 19 [0, 0, 1, 8] 8=true := by decide +kernel

private theorem p19_0_0_1 : sliceOK 19 [0, 0, 1] 1=true := by
  apply split_slice [0, 0, 1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤8 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p19_0_0_1_1
  · exact p19_0_0_1_2
  · exact p19_0_0_1_3
  · exact p19_0_0_1_4
  · exact p19_0_0_1_5
  · exact p19_0_0_1_6
  · exact p19_0_0_1_7
  · exact p19_0_0_1_8

private theorem p19_0_0_2 : sliceOK 19 [0, 0, 2] 2=true := by decide +kernel

private theorem p19_0_0_3 : sliceOK 19 [0, 0, 3] 3=true := by decide +kernel

private theorem p19_0_0_4 : sliceOK 19 [0, 0, 4] 4=true := by decide +kernel

private theorem p19_0_0_5 : sliceOK 19 [0, 0, 5] 5=true := by decide +kernel

private theorem p19_0_0_6 : sliceOK 19 [0, 0, 6] 6=true := by decide +kernel

private theorem p19_0_0_7 : sliceOK 19 [0, 0, 7] 7=true := by decide +kernel

private theorem p19_0_0_8 : sliceOK 19 [0, 0, 8] 8=true := by decide +kernel

private theorem p19_0_0 : sliceOK 19 [0, 0] 0=true := by
  apply split_slice [0, 0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤8 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p19_0_0_0
  · exact p19_0_0_1
  · exact p19_0_0_2
  · exact p19_0_0_3
  · exact p19_0_0_4
  · exact p19_0_0_5
  · exact p19_0_0_6
  · exact p19_0_0_7
  · exact p19_0_0_8

private theorem p19_0_1_1_1 : sliceOK 19 [0, 1, 1, 1] 1=true := by decide +kernel

private theorem p19_0_1_1_2 : sliceOK 19 [0, 1, 1, 2] 2=true := by decide +kernel

private theorem p19_0_1_1_3 : sliceOK 19 [0, 1, 1, 3] 3=true := by decide +kernel

private theorem p19_0_1_1_4 : sliceOK 19 [0, 1, 1, 4] 4=true := by decide +kernel

private theorem p19_0_1_1_5 : sliceOK 19 [0, 1, 1, 5] 5=true := by decide +kernel

private theorem p19_0_1_1_6 : sliceOK 19 [0, 1, 1, 6] 6=true := by decide +kernel

private theorem p19_0_1_1_7 : sliceOK 19 [0, 1, 1, 7] 7=true := by decide +kernel

private theorem p19_0_1_1_8 : sliceOK 19 [0, 1, 1, 8] 8=true := by decide +kernel

private theorem p19_0_1_1 : sliceOK 19 [0, 1, 1] 1=true := by
  apply split_slice [0, 1, 1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤8 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p19_0_1_1_1
  · exact p19_0_1_1_2
  · exact p19_0_1_1_3
  · exact p19_0_1_1_4
  · exact p19_0_1_1_5
  · exact p19_0_1_1_6
  · exact p19_0_1_1_7
  · exact p19_0_1_1_8

private theorem p19_0_1_2 : sliceOK 19 [0, 1, 2] 2=true := by decide +kernel

private theorem p19_0_1_3 : sliceOK 19 [0, 1, 3] 3=true := by decide +kernel

private theorem p19_0_1_4 : sliceOK 19 [0, 1, 4] 4=true := by decide +kernel

private theorem p19_0_1_5 : sliceOK 19 [0, 1, 5] 5=true := by decide +kernel

private theorem p19_0_1_6 : sliceOK 19 [0, 1, 6] 6=true := by decide +kernel

private theorem p19_0_1_7 : sliceOK 19 [0, 1, 7] 7=true := by decide +kernel

private theorem p19_0_1_8 : sliceOK 19 [0, 1, 8] 8=true := by decide +kernel

private theorem p19_0_1 : sliceOK 19 [0, 1] 1=true := by
  apply split_slice [0, 1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤8 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p19_0_1_1
  · exact p19_0_1_2
  · exact p19_0_1_3
  · exact p19_0_1_4
  · exact p19_0_1_5
  · exact p19_0_1_6
  · exact p19_0_1_7
  · exact p19_0_1_8

private theorem p19_0_2_2 : sliceOK 19 [0, 2, 2] 2=true := by decide +kernel

private theorem p19_0_2_3 : sliceOK 19 [0, 2, 3] 3=true := by decide +kernel

private theorem p19_0_2_4 : sliceOK 19 [0, 2, 4] 4=true := by decide +kernel

private theorem p19_0_2_5 : sliceOK 19 [0, 2, 5] 5=true := by decide +kernel

private theorem p19_0_2_6 : sliceOK 19 [0, 2, 6] 6=true := by decide +kernel

private theorem p19_0_2_7 : sliceOK 19 [0, 2, 7] 7=true := by decide +kernel

private theorem p19_0_2_8 : sliceOK 19 [0, 2, 8] 8=true := by decide +kernel

private theorem p19_0_2 : sliceOK 19 [0, 2] 2=true := by
  apply split_slice [0, 2] 2 (by decide)
  intro a lo hi
  change 2≤a at lo
  change a≤8 at hi
  have allowed : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p19_0_2_2
  · exact p19_0_2_3
  · exact p19_0_2_4
  · exact p19_0_2_5
  · exact p19_0_2_6
  · exact p19_0_2_7
  · exact p19_0_2_8

private theorem p19_0_3 : sliceOK 19 [0, 3] 3=true := by decide +kernel

private theorem p19_0_4 : sliceOK 19 [0, 4] 4=true := by decide +kernel

private theorem p19_0_5 : sliceOK 19 [0, 5] 5=true := by decide +kernel

private theorem p19_0_6 : sliceOK 19 [0, 6] 6=true := by decide +kernel

private theorem p19_0_7 : sliceOK 19 [0, 7] 7=true := by decide +kernel

private theorem p19_0_8 : sliceOK 19 [0, 8] 8=true := by decide +kernel

theorem p19_0 : sliceOK 19 [0] 0=true := by
  apply split_slice [0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤8 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p19_0_0
  · exact p19_0_1
  · exact p19_0_2
  · exact p19_0_3
  · exact p19_0_4
  · exact p19_0_5
  · exact p19_0_6
  · exact p19_0_7
  · exact p19_0_8

end Erdos556External.C8Order27Profiles
