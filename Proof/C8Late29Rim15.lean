module
import all C8Late29Rim15Part01
import all C8Late29Rim15Part02
import all C8Late29Rim15Part03
import all C8Late29Rim15Part04
import all C8Late29Rim15Part05
import all C8Late29Rim15Part06
import all C8Late29Rim15Part07
import all C8Late29Rim15Part08
import all C8LateProfileBase

namespace Erdos556External.C8LateProfiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem p29_15_0_0_0_0 : sliceOK 29 15 [0, 0, 0, 0] 0=true := by
  apply split_slice [0, 0, 0, 0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤6 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_15_0_0_0_0_0
  · exact p29_15_0_0_0_0_1
  · exact p29_15_0_0_0_0_2
  · exact p29_15_0_0_0_0_3
  · exact p29_15_0_0_0_0_4
  · exact p29_15_0_0_0_0_5
  · exact p29_15_0_0_0_0_6

private theorem p29_15_0_0_0 : sliceOK 29 15 [0, 0, 0] 0=true := by
  apply split_slice [0, 0, 0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤6 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_15_0_0_0_0
  · exact p29_15_0_0_0_1
  · exact p29_15_0_0_0_2
  · exact p29_15_0_0_0_3
  · exact p29_15_0_0_0_4
  · exact p29_15_0_0_0_5
  · exact p29_15_0_0_0_6

private theorem p29_15_0_0 : sliceOK 29 15 [0, 0] 0=true := by
  apply split_slice [0, 0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤6 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_15_0_0_0
  · exact p29_15_0_0_1
  · exact p29_15_0_0_2
  · exact p29_15_0_0_3
  · exact p29_15_0_0_4
  · exact p29_15_0_0_5
  · exact p29_15_0_0_6

private theorem p29_15_0 : sliceOK 29 15 [0] 0=true := by
  apply split_slice [0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤6 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_15_0_0
  · exact p29_15_0_1
  · exact p29_15_0_2
  · exact p29_15_0_3
  · exact p29_15_0_4
  · exact p29_15_0_5
  · exact p29_15_0_6

private theorem p29_15_1 : sliceOK 29 15 [1] 1=true := by
  apply split_slice [1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤6 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_15_1_1
  · exact p29_15_1_2
  · exact p29_15_1_3
  · exact p29_15_1_4
  · exact p29_15_1_5
  · exact p29_15_1_6

theorem whole29Rim15 : sliceOK 29 15 [] 0=true := by
  apply split_slice [] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤6 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_15_0
  · exact p29_15_1
  · exact p29_15_2
  · exact p29_15_3
  · exact p29_15_4
  · exact p29_15_5
  · exact p29_15_6

end Erdos556External.C8LateProfiles
