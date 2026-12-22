module
import all C8LateProfileBase

namespace Erdos556External.C8LateProfiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem p29_19_2_2_2_2_2 : sliceOK 29 19 [2, 2, 2, 2, 2] 2=true := by decide +kernel

private theorem p29_19_2_2_2_2_3 : sliceOK 29 19 [2, 2, 2, 2, 3] 3=true := by decide +kernel

private theorem p29_19_2_2_2_2_4 : sliceOK 29 19 [2, 2, 2, 2, 4] 4=true := by decide +kernel

private theorem p29_19_2_2_2_2_5 : sliceOK 29 19 [2, 2, 2, 2, 5] 5=true := by decide +kernel

private theorem p29_19_2_2_2_2_6 : sliceOK 29 19 [2, 2, 2, 2, 6] 6=true := by decide +kernel

private theorem p29_19_2_2_2_2_7 : sliceOK 29 19 [2, 2, 2, 2, 7] 7=true := by decide +kernel

private theorem p29_19_2_2_2_2_8 : sliceOK 29 19 [2, 2, 2, 2, 8] 8=true := by decide +kernel

private theorem p29_19_2_2_2_2 : sliceOK 29 19 [2, 2, 2, 2] 2=true := by
  apply split_slice [2, 2, 2, 2] 2 (by decide)
  intro a lo hi
  change 2≤a at lo
  change a≤8 at hi
  have allowed : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_19_2_2_2_2_2
  · exact p29_19_2_2_2_2_3
  · exact p29_19_2_2_2_2_4
  · exact p29_19_2_2_2_2_5
  · exact p29_19_2_2_2_2_6
  · exact p29_19_2_2_2_2_7
  · exact p29_19_2_2_2_2_8

private theorem p29_19_2_2_2_3 : sliceOK 29 19 [2, 2, 2, 3] 3=true := by decide +kernel

private theorem p29_19_2_2_2_4 : sliceOK 29 19 [2, 2, 2, 4] 4=true := by decide +kernel

private theorem p29_19_2_2_2_5 : sliceOK 29 19 [2, 2, 2, 5] 5=true := by decide +kernel

private theorem p29_19_2_2_2_6 : sliceOK 29 19 [2, 2, 2, 6] 6=true := by decide +kernel

private theorem p29_19_2_2_2_7 : sliceOK 29 19 [2, 2, 2, 7] 7=true := by decide +kernel

private theorem p29_19_2_2_2_8 : sliceOK 29 19 [2, 2, 2, 8] 8=true := by decide +kernel

private theorem p29_19_2_2_2 : sliceOK 29 19 [2, 2, 2] 2=true := by
  apply split_slice [2, 2, 2] 2 (by decide)
  intro a lo hi
  change 2≤a at lo
  change a≤8 at hi
  have allowed : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_19_2_2_2_2
  · exact p29_19_2_2_2_3
  · exact p29_19_2_2_2_4
  · exact p29_19_2_2_2_5
  · exact p29_19_2_2_2_6
  · exact p29_19_2_2_2_7
  · exact p29_19_2_2_2_8

private theorem p29_19_2_2_3 : sliceOK 29 19 [2, 2, 3] 3=true := by decide +kernel

private theorem p29_19_2_2_4 : sliceOK 29 19 [2, 2, 4] 4=true := by decide +kernel

private theorem p29_19_2_2_5 : sliceOK 29 19 [2, 2, 5] 5=true := by decide +kernel

private theorem p29_19_2_2_6 : sliceOK 29 19 [2, 2, 6] 6=true := by decide +kernel

private theorem p29_19_2_2_7 : sliceOK 29 19 [2, 2, 7] 7=true := by decide +kernel

private theorem p29_19_2_2_8 : sliceOK 29 19 [2, 2, 8] 8=true := by decide +kernel

private theorem p29_19_2_2 : sliceOK 29 19 [2, 2] 2=true := by
  apply split_slice [2, 2] 2 (by decide)
  intro a lo hi
  change 2≤a at lo
  change a≤8 at hi
  have allowed : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_19_2_2_2
  · exact p29_19_2_2_3
  · exact p29_19_2_2_4
  · exact p29_19_2_2_5
  · exact p29_19_2_2_6
  · exact p29_19_2_2_7
  · exact p29_19_2_2_8

private theorem p29_19_2_3_3 : sliceOK 29 19 [2, 3, 3] 3=true := by decide +kernel

private theorem p29_19_2_3_4 : sliceOK 29 19 [2, 3, 4] 4=true := by decide +kernel

private theorem p29_19_2_3_5 : sliceOK 29 19 [2, 3, 5] 5=true := by decide +kernel

private theorem p29_19_2_3_6 : sliceOK 29 19 [2, 3, 6] 6=true := by decide +kernel

private theorem p29_19_2_3_7 : sliceOK 29 19 [2, 3, 7] 7=true := by decide +kernel

private theorem p29_19_2_3_8 : sliceOK 29 19 [2, 3, 8] 8=true := by decide +kernel

private theorem p29_19_2_3 : sliceOK 29 19 [2, 3] 3=true := by
  apply split_slice [2, 3] 3 (by decide)
  intro a lo hi
  change 3≤a at lo
  change a≤8 at hi
  have allowed : a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_19_2_3_3
  · exact p29_19_2_3_4
  · exact p29_19_2_3_5
  · exact p29_19_2_3_6
  · exact p29_19_2_3_7
  · exact p29_19_2_3_8

private theorem p29_19_2_4 : sliceOK 29 19 [2, 4] 4=true := by decide +kernel

private theorem p29_19_2_5 : sliceOK 29 19 [2, 5] 5=true := by decide +kernel

private theorem p29_19_2_6 : sliceOK 29 19 [2, 6] 6=true := by decide +kernel

private theorem p29_19_2_7 : sliceOK 29 19 [2, 7] 7=true := by decide +kernel

private theorem p29_19_2_8 : sliceOK 29 19 [2, 8] 8=true := by decide +kernel

theorem p29_19_2 : sliceOK 29 19 [2] 2=true := by
  apply split_slice [2] 2 (by decide)
  intro a lo hi
  change 2≤a at lo
  change a≤8 at hi
  have allowed : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_19_2_2
  · exact p29_19_2_3
  · exact p29_19_2_4
  · exact p29_19_2_5
  · exact p29_19_2_6
  · exact p29_19_2_7
  · exact p29_19_2_8

end Erdos556External.C8LateProfiles
