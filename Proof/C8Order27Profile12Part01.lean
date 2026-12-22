module
import all C8Order27ProfileBase

namespace Erdos556External.C8Order27Profiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem p12_0_0_0_0_0_0_0_0_0 : sliceOK 12 [0, 0, 0, 0, 0, 0, 0, 0, 0] 0=true := by decide +kernel

private theorem p12_0_0_0_0_0_0_0_0_1 : sliceOK 12 [0, 0, 0, 0, 0, 0, 0, 0, 1] 1=true := by decide +kernel

private theorem p12_0_0_0_0_0_0_0_0_2 : sliceOK 12 [0, 0, 0, 0, 0, 0, 0, 0, 2] 2=true := by decide +kernel

private theorem p12_0_0_0_0_0_0_0_0_3 : sliceOK 12 [0, 0, 0, 0, 0, 0, 0, 0, 3] 3=true := by decide +kernel

private theorem p12_0_0_0_0_0_0_0_0_4 : sliceOK 12 [0, 0, 0, 0, 0, 0, 0, 0, 4] 4=true := by decide +kernel

private theorem p12_0_0_0_0_0_0_0_0_5 : sliceOK 12 [0, 0, 0, 0, 0, 0, 0, 0, 5] 5=true := by decide +kernel

private theorem p12_0_0_0_0_0_0_0_0 : sliceOK 12 [0, 0, 0, 0, 0, 0, 0, 0] 0=true := by
  apply split_slice [0, 0, 0, 0, 0, 0, 0, 0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤5 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p12_0_0_0_0_0_0_0_0_0
  · exact p12_0_0_0_0_0_0_0_0_1
  · exact p12_0_0_0_0_0_0_0_0_2
  · exact p12_0_0_0_0_0_0_0_0_3
  · exact p12_0_0_0_0_0_0_0_0_4
  · exact p12_0_0_0_0_0_0_0_0_5

private theorem p12_0_0_0_0_0_0_0_1 : sliceOK 12 [0, 0, 0, 0, 0, 0, 0, 1] 1=true := by decide +kernel

private theorem p12_0_0_0_0_0_0_0_2 : sliceOK 12 [0, 0, 0, 0, 0, 0, 0, 2] 2=true := by decide +kernel

private theorem p12_0_0_0_0_0_0_0_3 : sliceOK 12 [0, 0, 0, 0, 0, 0, 0, 3] 3=true := by decide +kernel

private theorem p12_0_0_0_0_0_0_0_4 : sliceOK 12 [0, 0, 0, 0, 0, 0, 0, 4] 4=true := by decide +kernel

private theorem p12_0_0_0_0_0_0_0_5 : sliceOK 12 [0, 0, 0, 0, 0, 0, 0, 5] 5=true := by decide +kernel

private theorem p12_0_0_0_0_0_0_0 : sliceOK 12 [0, 0, 0, 0, 0, 0, 0] 0=true := by
  apply split_slice [0, 0, 0, 0, 0, 0, 0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤5 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p12_0_0_0_0_0_0_0_0
  · exact p12_0_0_0_0_0_0_0_1
  · exact p12_0_0_0_0_0_0_0_2
  · exact p12_0_0_0_0_0_0_0_3
  · exact p12_0_0_0_0_0_0_0_4
  · exact p12_0_0_0_0_0_0_0_5

private theorem p12_0_0_0_0_0_0_1 : sliceOK 12 [0, 0, 0, 0, 0, 0, 1] 1=true := by decide +kernel

private theorem p12_0_0_0_0_0_0_2 : sliceOK 12 [0, 0, 0, 0, 0, 0, 2] 2=true := by decide +kernel

private theorem p12_0_0_0_0_0_0_3 : sliceOK 12 [0, 0, 0, 0, 0, 0, 3] 3=true := by decide +kernel

private theorem p12_0_0_0_0_0_0_4 : sliceOK 12 [0, 0, 0, 0, 0, 0, 4] 4=true := by decide +kernel

private theorem p12_0_0_0_0_0_0_5 : sliceOK 12 [0, 0, 0, 0, 0, 0, 5] 5=true := by decide +kernel

private theorem p12_0_0_0_0_0_0 : sliceOK 12 [0, 0, 0, 0, 0, 0] 0=true := by
  apply split_slice [0, 0, 0, 0, 0, 0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤5 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p12_0_0_0_0_0_0_0
  · exact p12_0_0_0_0_0_0_1
  · exact p12_0_0_0_0_0_0_2
  · exact p12_0_0_0_0_0_0_3
  · exact p12_0_0_0_0_0_0_4
  · exact p12_0_0_0_0_0_0_5

private theorem p12_0_0_0_0_0_1_1 : sliceOK 12 [0, 0, 0, 0, 0, 1, 1] 1=true := by decide +kernel

private theorem p12_0_0_0_0_0_1_2 : sliceOK 12 [0, 0, 0, 0, 0, 1, 2] 2=true := by decide +kernel

private theorem p12_0_0_0_0_0_1_3 : sliceOK 12 [0, 0, 0, 0, 0, 1, 3] 3=true := by decide +kernel

private theorem p12_0_0_0_0_0_1_4 : sliceOK 12 [0, 0, 0, 0, 0, 1, 4] 4=true := by decide +kernel

private theorem p12_0_0_0_0_0_1_5 : sliceOK 12 [0, 0, 0, 0, 0, 1, 5] 5=true := by decide +kernel

private theorem p12_0_0_0_0_0_1 : sliceOK 12 [0, 0, 0, 0, 0, 1] 1=true := by
  apply split_slice [0, 0, 0, 0, 0, 1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤5 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p12_0_0_0_0_0_1_1
  · exact p12_0_0_0_0_0_1_2
  · exact p12_0_0_0_0_0_1_3
  · exact p12_0_0_0_0_0_1_4
  · exact p12_0_0_0_0_0_1_5

private theorem p12_0_0_0_0_0_2 : sliceOK 12 [0, 0, 0, 0, 0, 2] 2=true := by decide +kernel

private theorem p12_0_0_0_0_0_3 : sliceOK 12 [0, 0, 0, 0, 0, 3] 3=true := by decide +kernel

private theorem p12_0_0_0_0_0_4 : sliceOK 12 [0, 0, 0, 0, 0, 4] 4=true := by decide +kernel

private theorem p12_0_0_0_0_0_5 : sliceOK 12 [0, 0, 0, 0, 0, 5] 5=true := by decide +kernel

private theorem p12_0_0_0_0_0 : sliceOK 12 [0, 0, 0, 0, 0] 0=true := by
  apply split_slice [0, 0, 0, 0, 0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤5 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p12_0_0_0_0_0_0
  · exact p12_0_0_0_0_0_1
  · exact p12_0_0_0_0_0_2
  · exact p12_0_0_0_0_0_3
  · exact p12_0_0_0_0_0_4
  · exact p12_0_0_0_0_0_5

private theorem p12_0_0_0_0_1_1_1 : sliceOK 12 [0, 0, 0, 0, 1, 1, 1] 1=true := by decide +kernel

private theorem p12_0_0_0_0_1_1_2 : sliceOK 12 [0, 0, 0, 0, 1, 1, 2] 2=true := by decide +kernel

private theorem p12_0_0_0_0_1_1_3 : sliceOK 12 [0, 0, 0, 0, 1, 1, 3] 3=true := by decide +kernel

private theorem p12_0_0_0_0_1_1_4 : sliceOK 12 [0, 0, 0, 0, 1, 1, 4] 4=true := by decide +kernel

private theorem p12_0_0_0_0_1_1_5 : sliceOK 12 [0, 0, 0, 0, 1, 1, 5] 5=true := by decide +kernel

private theorem p12_0_0_0_0_1_1 : sliceOK 12 [0, 0, 0, 0, 1, 1] 1=true := by
  apply split_slice [0, 0, 0, 0, 1, 1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤5 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p12_0_0_0_0_1_1_1
  · exact p12_0_0_0_0_1_1_2
  · exact p12_0_0_0_0_1_1_3
  · exact p12_0_0_0_0_1_1_4
  · exact p12_0_0_0_0_1_1_5

private theorem p12_0_0_0_0_1_2 : sliceOK 12 [0, 0, 0, 0, 1, 2] 2=true := by decide +kernel

private theorem p12_0_0_0_0_1_3 : sliceOK 12 [0, 0, 0, 0, 1, 3] 3=true := by decide +kernel

private theorem p12_0_0_0_0_1_4 : sliceOK 12 [0, 0, 0, 0, 1, 4] 4=true := by decide +kernel

private theorem p12_0_0_0_0_1_5 : sliceOK 12 [0, 0, 0, 0, 1, 5] 5=true := by decide +kernel

private theorem p12_0_0_0_0_1 : sliceOK 12 [0, 0, 0, 0, 1] 1=true := by
  apply split_slice [0, 0, 0, 0, 1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤5 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p12_0_0_0_0_1_1
  · exact p12_0_0_0_0_1_2
  · exact p12_0_0_0_0_1_3
  · exact p12_0_0_0_0_1_4
  · exact p12_0_0_0_0_1_5

private theorem p12_0_0_0_0_2 : sliceOK 12 [0, 0, 0, 0, 2] 2=true := by decide +kernel

private theorem p12_0_0_0_0_3 : sliceOK 12 [0, 0, 0, 0, 3] 3=true := by decide +kernel

private theorem p12_0_0_0_0_4 : sliceOK 12 [0, 0, 0, 0, 4] 4=true := by decide +kernel

private theorem p12_0_0_0_0_5 : sliceOK 12 [0, 0, 0, 0, 5] 5=true := by decide +kernel

private theorem p12_0_0_0_0 : sliceOK 12 [0, 0, 0, 0] 0=true := by
  apply split_slice [0, 0, 0, 0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤5 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p12_0_0_0_0_0
  · exact p12_0_0_0_0_1
  · exact p12_0_0_0_0_2
  · exact p12_0_0_0_0_3
  · exact p12_0_0_0_0_4
  · exact p12_0_0_0_0_5

private theorem p12_0_0_0_1_1_1_1 : sliceOK 12 [0, 0, 0, 1, 1, 1, 1] 1=true := by decide +kernel

private theorem p12_0_0_0_1_1_1_2 : sliceOK 12 [0, 0, 0, 1, 1, 1, 2] 2=true := by decide +kernel

private theorem p12_0_0_0_1_1_1_3 : sliceOK 12 [0, 0, 0, 1, 1, 1, 3] 3=true := by decide +kernel

private theorem p12_0_0_0_1_1_1_4 : sliceOK 12 [0, 0, 0, 1, 1, 1, 4] 4=true := by decide +kernel

private theorem p12_0_0_0_1_1_1_5 : sliceOK 12 [0, 0, 0, 1, 1, 1, 5] 5=true := by decide +kernel

private theorem p12_0_0_0_1_1_1 : sliceOK 12 [0, 0, 0, 1, 1, 1] 1=true := by
  apply split_slice [0, 0, 0, 1, 1, 1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤5 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p12_0_0_0_1_1_1_1
  · exact p12_0_0_0_1_1_1_2
  · exact p12_0_0_0_1_1_1_3
  · exact p12_0_0_0_1_1_1_4
  · exact p12_0_0_0_1_1_1_5

private theorem p12_0_0_0_1_1_2 : sliceOK 12 [0, 0, 0, 1, 1, 2] 2=true := by decide +kernel

private theorem p12_0_0_0_1_1_3 : sliceOK 12 [0, 0, 0, 1, 1, 3] 3=true := by decide +kernel

private theorem p12_0_0_0_1_1_4 : sliceOK 12 [0, 0, 0, 1, 1, 4] 4=true := by decide +kernel

private theorem p12_0_0_0_1_1_5 : sliceOK 12 [0, 0, 0, 1, 1, 5] 5=true := by decide +kernel

private theorem p12_0_0_0_1_1 : sliceOK 12 [0, 0, 0, 1, 1] 1=true := by
  apply split_slice [0, 0, 0, 1, 1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤5 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p12_0_0_0_1_1_1
  · exact p12_0_0_0_1_1_2
  · exact p12_0_0_0_1_1_3
  · exact p12_0_0_0_1_1_4
  · exact p12_0_0_0_1_1_5

private theorem p12_0_0_0_1_2 : sliceOK 12 [0, 0, 0, 1, 2] 2=true := by decide +kernel

private theorem p12_0_0_0_1_3 : sliceOK 12 [0, 0, 0, 1, 3] 3=true := by decide +kernel

private theorem p12_0_0_0_1_4 : sliceOK 12 [0, 0, 0, 1, 4] 4=true := by decide +kernel

private theorem p12_0_0_0_1_5 : sliceOK 12 [0, 0, 0, 1, 5] 5=true := by decide +kernel

private theorem p12_0_0_0_1 : sliceOK 12 [0, 0, 0, 1] 1=true := by
  apply split_slice [0, 0, 0, 1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤5 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · exact p12_0_0_0_1_1
  · exact p12_0_0_0_1_2
  · exact p12_0_0_0_1_3
  · exact p12_0_0_0_1_4
  · exact p12_0_0_0_1_5

private theorem p12_0_0_0_2 : sliceOK 12 [0, 0, 0, 2] 2=true := by decide +kernel

private theorem p12_0_0_0_3 : sliceOK 12 [0, 0, 0, 3] 3=true := by decide +kernel

private theorem p12_0_0_0_4 : sliceOK 12 [0, 0, 0, 4] 4=true := by decide +kernel

private theorem p12_0_0_0_5 : sliceOK 12 [0, 0, 0, 5] 5=true := by decide +kernel

theorem p12_0_0_0 : sliceOK 12 [0, 0, 0] 0=true := by
  apply split_slice [0, 0, 0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤5 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p12_0_0_0_0
  · exact p12_0_0_0_1
  · exact p12_0_0_0_2
  · exact p12_0_0_0_3
  · exact p12_0_0_0_4
  · exact p12_0_0_0_5

end Erdos556External.C8Order27Profiles
