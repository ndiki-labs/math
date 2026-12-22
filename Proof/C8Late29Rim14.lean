module
import all C8Late29Rim14Part01
import all C8Late29Rim14Part02
import all C8Late29Rim14Part03
import all C8Late29Rim14Part04
import all C8Late29Rim14Part05
import all C8Late29Rim14Part06
import all C8Late29Rim14Part07
import all C8Late29Rim14Part08
import all C8Late29Rim14Part09
import all C8Late29Rim14Part10
import all C8Late29Rim14Part11
import all C8LateProfileBase

namespace Erdos556External.C8LateProfiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem p29_14_0_0_0_0_0 : sliceOK 29 14 [0, 0, 0, 0, 0] 0=true := by
  apply split_slice [0, 0, 0, 0, 0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤6 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_14_0_0_0_0_0_0
  · exact p29_14_0_0_0_0_0_1
  · exact p29_14_0_0_0_0_0_2
  · exact p29_14_0_0_0_0_0_3
  · exact p29_14_0_0_0_0_0_4
  · exact p29_14_0_0_0_0_0_5
  · exact p29_14_0_0_0_0_0_6

private theorem p29_14_0_0_0_0 : sliceOK 29 14 [0, 0, 0, 0] 0=true := by
  apply split_slice [0, 0, 0, 0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤6 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_14_0_0_0_0_0
  · exact p29_14_0_0_0_0_1
  · exact p29_14_0_0_0_0_2
  · exact p29_14_0_0_0_0_3
  · exact p29_14_0_0_0_0_4
  · exact p29_14_0_0_0_0_5
  · exact p29_14_0_0_0_0_6

private theorem p29_14_0_0_0 : sliceOK 29 14 [0, 0, 0] 0=true := by
  apply split_slice [0, 0, 0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤6 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_14_0_0_0_0
  · exact p29_14_0_0_0_1
  · exact p29_14_0_0_0_2
  · exact p29_14_0_0_0_3
  · exact p29_14_0_0_0_4
  · exact p29_14_0_0_0_5
  · exact p29_14_0_0_0_6

private theorem p29_14_0_0 : sliceOK 29 14 [0, 0] 0=true := by
  apply split_slice [0, 0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤6 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_14_0_0_0
  · exact p29_14_0_0_1
  · exact p29_14_0_0_2
  · exact p29_14_0_0_3
  · exact p29_14_0_0_4
  · exact p29_14_0_0_5
  · exact p29_14_0_0_6

private theorem p29_14_0_1 : sliceOK 29 14 [0, 1] 1=true := by
  apply split_slice [0, 1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤6 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_14_0_1_1
  · exact p29_14_0_1_2
  · exact p29_14_0_1_3
  · exact p29_14_0_1_4
  · exact p29_14_0_1_5
  · exact p29_14_0_1_6

private theorem p29_14_0 : sliceOK 29 14 [0] 0=true := by
  apply split_slice [0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤6 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_14_0_0
  · exact p29_14_0_1
  · exact p29_14_0_2
  · exact p29_14_0_3
  · exact p29_14_0_4
  · exact p29_14_0_5
  · exact p29_14_0_6

private theorem p29_14_1_1 : sliceOK 29 14 [1, 1] 1=true := by
  apply split_slice [1, 1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤6 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_14_1_1_1
  · exact p29_14_1_1_2
  · exact p29_14_1_1_3
  · exact p29_14_1_1_4
  · exact p29_14_1_1_5
  · exact p29_14_1_1_6

private theorem p29_14_1 : sliceOK 29 14 [1] 1=true := by
  apply split_slice [1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤6 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_14_1_1
  · exact p29_14_1_2
  · exact p29_14_1_3
  · exact p29_14_1_4
  · exact p29_14_1_5
  · exact p29_14_1_6

theorem whole29Rim14 : sliceOK 29 14 [] 0=true := by
  apply split_slice [] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤6 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_14_0
  · exact p29_14_1
  · exact p29_14_2
  · exact p29_14_3
  · exact p29_14_4
  · exact p29_14_5
  · exact p29_14_6

end Erdos556External.C8LateProfiles
