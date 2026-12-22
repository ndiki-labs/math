module
import all C8Late29Rim17Part01
import all C8Late29Rim17Part02
import all C8Late29Rim17Part03
import all C8Late29Rim17Part04
import all C8Late29Rim17Part05
import all C8Late29Rim17Part06
import all C8Late29Rim17Part07
import all C8Late29Rim17Part08
import all C8Late29Rim17Part09
import all C8Late29Rim17Part10
import all C8LateProfileBase

namespace Erdos556External.C8LateProfiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem p29_17_0_0_0 : sliceOK 29 17 [0, 0, 0] 0=true := by
  apply split_slice [0, 0, 0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤7 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_17_0_0_0_0
  · exact p29_17_0_0_0_1
  · exact p29_17_0_0_0_2
  · exact p29_17_0_0_0_3
  · exact p29_17_0_0_0_4
  · exact p29_17_0_0_0_5
  · exact p29_17_0_0_0_6
  · exact p29_17_0_0_0_7

private theorem p29_17_0_0 : sliceOK 29 17 [0, 0] 0=true := by
  apply split_slice [0, 0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤7 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_17_0_0_0
  · exact p29_17_0_0_1
  · exact p29_17_0_0_2
  · exact p29_17_0_0_3
  · exact p29_17_0_0_4
  · exact p29_17_0_0_5
  · exact p29_17_0_0_6
  · exact p29_17_0_0_7

private theorem p29_17_0_1 : sliceOK 29 17 [0, 1] 1=true := by
  apply split_slice [0, 1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤7 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_17_0_1_1
  · exact p29_17_0_1_2
  · exact p29_17_0_1_3
  · exact p29_17_0_1_4
  · exact p29_17_0_1_5
  · exact p29_17_0_1_6
  · exact p29_17_0_1_7

private theorem p29_17_0 : sliceOK 29 17 [0] 0=true := by
  apply split_slice [0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤7 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_17_0_0
  · exact p29_17_0_1
  · exact p29_17_0_2
  · exact p29_17_0_3
  · exact p29_17_0_4
  · exact p29_17_0_5
  · exact p29_17_0_6
  · exact p29_17_0_7

private theorem p29_17_1_1 : sliceOK 29 17 [1, 1] 1=true := by
  apply split_slice [1, 1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤7 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_17_1_1_1
  · exact p29_17_1_1_2
  · exact p29_17_1_1_3
  · exact p29_17_1_1_4
  · exact p29_17_1_1_5
  · exact p29_17_1_1_6
  · exact p29_17_1_1_7

private theorem p29_17_1 : sliceOK 29 17 [1] 1=true := by
  apply split_slice [1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤7 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_17_1_1
  · exact p29_17_1_2
  · exact p29_17_1_3
  · exact p29_17_1_4
  · exact p29_17_1_5
  · exact p29_17_1_6
  · exact p29_17_1_7

theorem whole29Rim17 : sliceOK 29 17 [] 0=true := by
  apply split_slice [] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤7 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_17_0
  · exact p29_17_1
  · exact p29_17_2
  · exact p29_17_3
  · exact p29_17_4
  · exact p29_17_5
  · exact p29_17_6
  · exact p29_17_7

end Erdos556External.C8LateProfiles
