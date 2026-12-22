module
import all C8Order27ProfileBase

namespace Erdos556External.C8Order27Profiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem p14_1_1_1_1_1_1_1 : sliceOK 14 [1, 1, 1, 1, 1, 1, 1] 1=true := by decide +kernel

private theorem p14_1_1_1_1_1_1_2 : sliceOK 14 [1, 1, 1, 1, 1, 1, 2] 2=true := by decide +kernel

private theorem p14_1_1_1_1_1_1_3 : sliceOK 14 [1, 1, 1, 1, 1, 1, 3] 3=true := by decide +kernel

private theorem p14_1_1_1_1_1_1_4 : sliceOK 14 [1, 1, 1, 1, 1, 1, 4] 4=true := by decide +kernel

private theorem p14_1_1_1_1_1_1_5 : sliceOK 14 [1, 1, 1, 1, 1, 1, 5] 5=true := by decide +kernel

private theorem p14_1_1_1_1_1_1_6 : sliceOK 14 [1, 1, 1, 1, 1, 1, 6] 6=true := by decide +kernel

private theorem p14_1_1_1_1_1_1 : sliceOK 14 [1, 1, 1, 1, 1, 1] 1=true := by
  apply split_slice [1, 1, 1, 1, 1, 1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤6 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p14_1_1_1_1_1_1_1
  · exact p14_1_1_1_1_1_1_2
  · exact p14_1_1_1_1_1_1_3
  · exact p14_1_1_1_1_1_1_4
  · exact p14_1_1_1_1_1_1_5
  · exact p14_1_1_1_1_1_1_6

private theorem p14_1_1_1_1_1_2 : sliceOK 14 [1, 1, 1, 1, 1, 2] 2=true := by decide +kernel

private theorem p14_1_1_1_1_1_3 : sliceOK 14 [1, 1, 1, 1, 1, 3] 3=true := by decide +kernel

private theorem p14_1_1_1_1_1_4 : sliceOK 14 [1, 1, 1, 1, 1, 4] 4=true := by decide +kernel

private theorem p14_1_1_1_1_1_5 : sliceOK 14 [1, 1, 1, 1, 1, 5] 5=true := by decide +kernel

private theorem p14_1_1_1_1_1_6 : sliceOK 14 [1, 1, 1, 1, 1, 6] 6=true := by decide +kernel

private theorem p14_1_1_1_1_1 : sliceOK 14 [1, 1, 1, 1, 1] 1=true := by
  apply split_slice [1, 1, 1, 1, 1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤6 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p14_1_1_1_1_1_1
  · exact p14_1_1_1_1_1_2
  · exact p14_1_1_1_1_1_3
  · exact p14_1_1_1_1_1_4
  · exact p14_1_1_1_1_1_5
  · exact p14_1_1_1_1_1_6

private theorem p14_1_1_1_1_2 : sliceOK 14 [1, 1, 1, 1, 2] 2=true := by decide +kernel

private theorem p14_1_1_1_1_3 : sliceOK 14 [1, 1, 1, 1, 3] 3=true := by decide +kernel

private theorem p14_1_1_1_1_4 : sliceOK 14 [1, 1, 1, 1, 4] 4=true := by decide +kernel

private theorem p14_1_1_1_1_5 : sliceOK 14 [1, 1, 1, 1, 5] 5=true := by decide +kernel

private theorem p14_1_1_1_1_6 : sliceOK 14 [1, 1, 1, 1, 6] 6=true := by decide +kernel

private theorem p14_1_1_1_1 : sliceOK 14 [1, 1, 1, 1] 1=true := by
  apply split_slice [1, 1, 1, 1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤6 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p14_1_1_1_1_1
  · exact p14_1_1_1_1_2
  · exact p14_1_1_1_1_3
  · exact p14_1_1_1_1_4
  · exact p14_1_1_1_1_5
  · exact p14_1_1_1_1_6

private theorem p14_1_1_1_2_2 : sliceOK 14 [1, 1, 1, 2, 2] 2=true := by decide +kernel

private theorem p14_1_1_1_2_3 : sliceOK 14 [1, 1, 1, 2, 3] 3=true := by decide +kernel

private theorem p14_1_1_1_2_4 : sliceOK 14 [1, 1, 1, 2, 4] 4=true := by decide +kernel

private theorem p14_1_1_1_2_5 : sliceOK 14 [1, 1, 1, 2, 5] 5=true := by decide +kernel

private theorem p14_1_1_1_2_6 : sliceOK 14 [1, 1, 1, 2, 6] 6=true := by decide +kernel

private theorem p14_1_1_1_2 : sliceOK 14 [1, 1, 1, 2] 2=true := by
  apply split_slice [1, 1, 1, 2] 2 (by decide)
  intro a lo hi
  change 2≤a at lo
  change a≤6 at hi
  have allowed : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p14_1_1_1_2_2
  · exact p14_1_1_1_2_3
  · exact p14_1_1_1_2_4
  · exact p14_1_1_1_2_5
  · exact p14_1_1_1_2_6

private theorem p14_1_1_1_3 : sliceOK 14 [1, 1, 1, 3] 3=true := by decide +kernel

private theorem p14_1_1_1_4 : sliceOK 14 [1, 1, 1, 4] 4=true := by decide +kernel

private theorem p14_1_1_1_5 : sliceOK 14 [1, 1, 1, 5] 5=true := by decide +kernel

private theorem p14_1_1_1_6 : sliceOK 14 [1, 1, 1, 6] 6=true := by decide +kernel

private theorem p14_1_1_1 : sliceOK 14 [1, 1, 1] 1=true := by
  apply split_slice [1, 1, 1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤6 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p14_1_1_1_1
  · exact p14_1_1_1_2
  · exact p14_1_1_1_3
  · exact p14_1_1_1_4
  · exact p14_1_1_1_5
  · exact p14_1_1_1_6

private theorem p14_1_1_2_2_2 : sliceOK 14 [1, 1, 2, 2, 2] 2=true := by decide +kernel

private theorem p14_1_1_2_2_3 : sliceOK 14 [1, 1, 2, 2, 3] 3=true := by decide +kernel

private theorem p14_1_1_2_2_4 : sliceOK 14 [1, 1, 2, 2, 4] 4=true := by decide +kernel

private theorem p14_1_1_2_2_5 : sliceOK 14 [1, 1, 2, 2, 5] 5=true := by decide +kernel

private theorem p14_1_1_2_2_6 : sliceOK 14 [1, 1, 2, 2, 6] 6=true := by decide +kernel

private theorem p14_1_1_2_2 : sliceOK 14 [1, 1, 2, 2] 2=true := by
  apply split_slice [1, 1, 2, 2] 2 (by decide)
  intro a lo hi
  change 2≤a at lo
  change a≤6 at hi
  have allowed : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p14_1_1_2_2_2
  · exact p14_1_1_2_2_3
  · exact p14_1_1_2_2_4
  · exact p14_1_1_2_2_5
  · exact p14_1_1_2_2_6

private theorem p14_1_1_2_3 : sliceOK 14 [1, 1, 2, 3] 3=true := by decide +kernel

private theorem p14_1_1_2_4 : sliceOK 14 [1, 1, 2, 4] 4=true := by decide +kernel

private theorem p14_1_1_2_5 : sliceOK 14 [1, 1, 2, 5] 5=true := by decide +kernel

private theorem p14_1_1_2_6 : sliceOK 14 [1, 1, 2, 6] 6=true := by decide +kernel

private theorem p14_1_1_2 : sliceOK 14 [1, 1, 2] 2=true := by
  apply split_slice [1, 1, 2] 2 (by decide)
  intro a lo hi
  change 2≤a at lo
  change a≤6 at hi
  have allowed : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p14_1_1_2_2
  · exact p14_1_1_2_3
  · exact p14_1_1_2_4
  · exact p14_1_1_2_5
  · exact p14_1_1_2_6

private theorem p14_1_1_3 : sliceOK 14 [1, 1, 3] 3=true := by decide +kernel

private theorem p14_1_1_4 : sliceOK 14 [1, 1, 4] 4=true := by decide +kernel

private theorem p14_1_1_5 : sliceOK 14 [1, 1, 5] 5=true := by decide +kernel

private theorem p14_1_1_6 : sliceOK 14 [1, 1, 6] 6=true := by decide +kernel

private theorem p14_1_1 : sliceOK 14 [1, 1] 1=true := by
  apply split_slice [1, 1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤6 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p14_1_1_1
  · exact p14_1_1_2
  · exact p14_1_1_3
  · exact p14_1_1_4
  · exact p14_1_1_5
  · exact p14_1_1_6

private theorem p14_1_2_2_2_2 : sliceOK 14 [1, 2, 2, 2, 2] 2=true := by decide +kernel

private theorem p14_1_2_2_2_3 : sliceOK 14 [1, 2, 2, 2, 3] 3=true := by decide +kernel

private theorem p14_1_2_2_2_4 : sliceOK 14 [1, 2, 2, 2, 4] 4=true := by decide +kernel

private theorem p14_1_2_2_2_5 : sliceOK 14 [1, 2, 2, 2, 5] 5=true := by decide +kernel

private theorem p14_1_2_2_2_6 : sliceOK 14 [1, 2, 2, 2, 6] 6=true := by decide +kernel

private theorem p14_1_2_2_2 : sliceOK 14 [1, 2, 2, 2] 2=true := by
  apply split_slice [1, 2, 2, 2] 2 (by decide)
  intro a lo hi
  change 2≤a at lo
  change a≤6 at hi
  have allowed : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p14_1_2_2_2_2
  · exact p14_1_2_2_2_3
  · exact p14_1_2_2_2_4
  · exact p14_1_2_2_2_5
  · exact p14_1_2_2_2_6

private theorem p14_1_2_2_3 : sliceOK 14 [1, 2, 2, 3] 3=true := by decide +kernel

private theorem p14_1_2_2_4 : sliceOK 14 [1, 2, 2, 4] 4=true := by decide +kernel

private theorem p14_1_2_2_5 : sliceOK 14 [1, 2, 2, 5] 5=true := by decide +kernel

private theorem p14_1_2_2_6 : sliceOK 14 [1, 2, 2, 6] 6=true := by decide +kernel

private theorem p14_1_2_2 : sliceOK 14 [1, 2, 2] 2=true := by
  apply split_slice [1, 2, 2] 2 (by decide)
  intro a lo hi
  change 2≤a at lo
  change a≤6 at hi
  have allowed : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p14_1_2_2_2
  · exact p14_1_2_2_3
  · exact p14_1_2_2_4
  · exact p14_1_2_2_5
  · exact p14_1_2_2_6

private theorem p14_1_2_3 : sliceOK 14 [1, 2, 3] 3=true := by decide +kernel

private theorem p14_1_2_4 : sliceOK 14 [1, 2, 4] 4=true := by decide +kernel

private theorem p14_1_2_5 : sliceOK 14 [1, 2, 5] 5=true := by decide +kernel

private theorem p14_1_2_6 : sliceOK 14 [1, 2, 6] 6=true := by decide +kernel

private theorem p14_1_2 : sliceOK 14 [1, 2] 2=true := by
  apply split_slice [1, 2] 2 (by decide)
  intro a lo hi
  change 2≤a at lo
  change a≤6 at hi
  have allowed : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p14_1_2_2
  · exact p14_1_2_3
  · exact p14_1_2_4
  · exact p14_1_2_5
  · exact p14_1_2_6

private theorem p14_1_3 : sliceOK 14 [1, 3] 3=true := by decide +kernel

private theorem p14_1_4 : sliceOK 14 [1, 4] 4=true := by decide +kernel

private theorem p14_1_5 : sliceOK 14 [1, 5] 5=true := by decide +kernel

private theorem p14_1_6 : sliceOK 14 [1, 6] 6=true := by decide +kernel

theorem p14_1 : sliceOK 14 [1] 1=true := by
  apply split_slice [1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤6 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p14_1_1
  · exact p14_1_2
  · exact p14_1_3
  · exact p14_1_4
  · exact p14_1_5
  · exact p14_1_6

end Erdos556External.C8Order27Profiles
