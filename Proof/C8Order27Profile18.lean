module
import all C8Order27ProfileBase

namespace Erdos556External.C8Order27Profiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem p18_0_0_0_0 : sliceOK 18 [0, 0, 0, 0] 0=true := by decide +kernel

private theorem p18_0_0_0_1 : sliceOK 18 [0, 0, 0, 1] 1=true := by decide +kernel

private theorem p18_0_0_0_2 : sliceOK 18 [0, 0, 0, 2] 2=true := by decide +kernel

private theorem p18_0_0_0_3 : sliceOK 18 [0, 0, 0, 3] 3=true := by decide +kernel

private theorem p18_0_0_0_4 : sliceOK 18 [0, 0, 0, 4] 4=true := by decide +kernel

private theorem p18_0_0_0_5 : sliceOK 18 [0, 0, 0, 5] 5=true := by decide +kernel

private theorem p18_0_0_0_6 : sliceOK 18 [0, 0, 0, 6] 6=true := by decide +kernel

private theorem p18_0_0_0 : sliceOK 18 [0, 0, 0] 0=true := by
  apply split_slice [0, 0, 0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤6 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p18_0_0_0_0
  · exact p18_0_0_0_1
  · exact p18_0_0_0_2
  · exact p18_0_0_0_3
  · exact p18_0_0_0_4
  · exact p18_0_0_0_5
  · exact p18_0_0_0_6

private theorem p18_0_0_1 : sliceOK 18 [0, 0, 1] 1=true := by decide +kernel

private theorem p18_0_0_2 : sliceOK 18 [0, 0, 2] 2=true := by decide +kernel

private theorem p18_0_0_3 : sliceOK 18 [0, 0, 3] 3=true := by decide +kernel

private theorem p18_0_0_4 : sliceOK 18 [0, 0, 4] 4=true := by decide +kernel

private theorem p18_0_0_5 : sliceOK 18 [0, 0, 5] 5=true := by decide +kernel

private theorem p18_0_0_6 : sliceOK 18 [0, 0, 6] 6=true := by decide +kernel

private theorem p18_0_0 : sliceOK 18 [0, 0] 0=true := by
  apply split_slice [0, 0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤6 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p18_0_0_0
  · exact p18_0_0_1
  · exact p18_0_0_2
  · exact p18_0_0_3
  · exact p18_0_0_4
  · exact p18_0_0_5
  · exact p18_0_0_6

private theorem p18_0_1_1 : sliceOK 18 [0, 1, 1] 1=true := by decide +kernel

private theorem p18_0_1_2 : sliceOK 18 [0, 1, 2] 2=true := by decide +kernel

private theorem p18_0_1_3 : sliceOK 18 [0, 1, 3] 3=true := by decide +kernel

private theorem p18_0_1_4 : sliceOK 18 [0, 1, 4] 4=true := by decide +kernel

private theorem p18_0_1_5 : sliceOK 18 [0, 1, 5] 5=true := by decide +kernel

private theorem p18_0_1_6 : sliceOK 18 [0, 1, 6] 6=true := by decide +kernel

private theorem p18_0_1 : sliceOK 18 [0, 1] 1=true := by
  apply split_slice [0, 1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤6 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p18_0_1_1
  · exact p18_0_1_2
  · exact p18_0_1_3
  · exact p18_0_1_4
  · exact p18_0_1_5
  · exact p18_0_1_6

private theorem p18_0_2 : sliceOK 18 [0, 2] 2=true := by decide +kernel

private theorem p18_0_3 : sliceOK 18 [0, 3] 3=true := by decide +kernel

private theorem p18_0_4 : sliceOK 18 [0, 4] 4=true := by decide +kernel

private theorem p18_0_5 : sliceOK 18 [0, 5] 5=true := by decide +kernel

private theorem p18_0_6 : sliceOK 18 [0, 6] 6=true := by decide +kernel

private theorem p18_0 : sliceOK 18 [0] 0=true := by
  apply split_slice [0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤6 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p18_0_0
  · exact p18_0_1
  · exact p18_0_2
  · exact p18_0_3
  · exact p18_0_4
  · exact p18_0_5
  · exact p18_0_6

private theorem p18_1_1_1 : sliceOK 18 [1, 1, 1] 1=true := by decide +kernel

private theorem p18_1_1_2 : sliceOK 18 [1, 1, 2] 2=true := by decide +kernel

private theorem p18_1_1_3 : sliceOK 18 [1, 1, 3] 3=true := by decide +kernel

private theorem p18_1_1_4 : sliceOK 18 [1, 1, 4] 4=true := by decide +kernel

private theorem p18_1_1_5 : sliceOK 18 [1, 1, 5] 5=true := by decide +kernel

private theorem p18_1_1_6 : sliceOK 18 [1, 1, 6] 6=true := by decide +kernel

private theorem p18_1_1 : sliceOK 18 [1, 1] 1=true := by
  apply split_slice [1, 1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤6 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p18_1_1_1
  · exact p18_1_1_2
  · exact p18_1_1_3
  · exact p18_1_1_4
  · exact p18_1_1_5
  · exact p18_1_1_6

private theorem p18_1_2 : sliceOK 18 [1, 2] 2=true := by decide +kernel

private theorem p18_1_3 : sliceOK 18 [1, 3] 3=true := by decide +kernel

private theorem p18_1_4 : sliceOK 18 [1, 4] 4=true := by decide +kernel

private theorem p18_1_5 : sliceOK 18 [1, 5] 5=true := by decide +kernel

private theorem p18_1_6 : sliceOK 18 [1, 6] 6=true := by decide +kernel

private theorem p18_1 : sliceOK 18 [1] 1=true := by
  apply split_slice [1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤6 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p18_1_1
  · exact p18_1_2
  · exact p18_1_3
  · exact p18_1_4
  · exact p18_1_5
  · exact p18_1_6

private theorem p18_2 : sliceOK 18 [2] 2=true := by decide +kernel

private theorem p18_3 : sliceOK 18 [3] 3=true := by decide +kernel

private theorem p18_4 : sliceOK 18 [4] 4=true := by decide +kernel

private theorem p18_5 : sliceOK 18 [5] 5=true := by decide +kernel

private theorem p18_6 : sliceOK 18 [6] 6=true := by decide +kernel

theorem whole18 : sliceOK 18 [] 0=true := by
  apply split_slice [] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤6 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p18_0
  · exact p18_1
  · exact p18_2
  · exact p18_3
  · exact p18_4
  · exact p18_5
  · exact p18_6

end Erdos556External.C8Order27Profiles
