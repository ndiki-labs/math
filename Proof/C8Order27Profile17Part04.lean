module
import all C8Order27ProfileBase

namespace Erdos556External.C8Order27Profiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem p17_2_2_2_2 : sliceOK 17 [2, 2, 2, 2] 2=true := by decide +kernel

private theorem p17_2_2_2_3 : sliceOK 17 [2, 2, 2, 3] 3=true := by decide +kernel

private theorem p17_2_2_2_4 : sliceOK 17 [2, 2, 2, 4] 4=true := by decide +kernel

private theorem p17_2_2_2_5 : sliceOK 17 [2, 2, 2, 5] 5=true := by decide +kernel

private theorem p17_2_2_2_6 : sliceOK 17 [2, 2, 2, 6] 6=true := by decide +kernel

private theorem p17_2_2_2_7 : sliceOK 17 [2, 2, 2, 7] 7=true := by decide +kernel

private theorem p17_2_2_2 : sliceOK 17 [2, 2, 2] 2=true := by
  apply split_slice [2, 2, 2] 2 (by decide)
  intro a lo hi
  change 2≤a at lo
  change a≤7 at hi
  have allowed : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p17_2_2_2_2
  · exact p17_2_2_2_3
  · exact p17_2_2_2_4
  · exact p17_2_2_2_5
  · exact p17_2_2_2_6
  · exact p17_2_2_2_7

private theorem p17_2_2_3 : sliceOK 17 [2, 2, 3] 3=true := by decide +kernel

private theorem p17_2_2_4 : sliceOK 17 [2, 2, 4] 4=true := by decide +kernel

private theorem p17_2_2_5 : sliceOK 17 [2, 2, 5] 5=true := by decide +kernel

private theorem p17_2_2_6 : sliceOK 17 [2, 2, 6] 6=true := by decide +kernel

private theorem p17_2_2_7 : sliceOK 17 [2, 2, 7] 7=true := by decide +kernel

private theorem p17_2_2 : sliceOK 17 [2, 2] 2=true := by
  apply split_slice [2, 2] 2 (by decide)
  intro a lo hi
  change 2≤a at lo
  change a≤7 at hi
  have allowed : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p17_2_2_2
  · exact p17_2_2_3
  · exact p17_2_2_4
  · exact p17_2_2_5
  · exact p17_2_2_6
  · exact p17_2_2_7

private theorem p17_2_3 : sliceOK 17 [2, 3] 3=true := by decide +kernel

private theorem p17_2_4 : sliceOK 17 [2, 4] 4=true := by decide +kernel

private theorem p17_2_5 : sliceOK 17 [2, 5] 5=true := by decide +kernel

private theorem p17_2_6 : sliceOK 17 [2, 6] 6=true := by decide +kernel

private theorem p17_2_7 : sliceOK 17 [2, 7] 7=true := by decide +kernel

theorem p17_2 : sliceOK 17 [2] 2=true := by
  apply split_slice [2] 2 (by decide)
  intro a lo hi
  change 2≤a at lo
  change a≤7 at hi
  have allowed : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p17_2_2
  · exact p17_2_3
  · exact p17_2_4
  · exact p17_2_5
  · exact p17_2_6
  · exact p17_2_7

private theorem p17_3_3 : sliceOK 17 [3, 3] 3=true := by decide +kernel

private theorem p17_3_4 : sliceOK 17 [3, 4] 4=true := by decide +kernel

private theorem p17_3_5 : sliceOK 17 [3, 5] 5=true := by decide +kernel

private theorem p17_3_6 : sliceOK 17 [3, 6] 6=true := by decide +kernel

private theorem p17_3_7 : sliceOK 17 [3, 7] 7=true := by decide +kernel

theorem p17_3 : sliceOK 17 [3] 3=true := by
  apply split_slice [3] 3 (by decide)
  intro a lo hi
  change 3≤a at lo
  change a≤7 at hi
  have allowed : a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p17_3_3
  · exact p17_3_4
  · exact p17_3_5
  · exact p17_3_6
  · exact p17_3_7

theorem p17_4 : sliceOK 17 [4] 4=true := by decide +kernel

theorem p17_5 : sliceOK 17 [5] 5=true := by decide +kernel

theorem p17_6 : sliceOK 17 [6] 6=true := by decide +kernel

theorem p17_7 : sliceOK 17 [7] 7=true := by decide +kernel

end Erdos556External.C8Order27Profiles
