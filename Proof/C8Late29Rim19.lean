module
import all C8Late29Rim19Part01
import all C8Late29Rim19Part02
import all C8Late29Rim19Part03
import all C8Late29Rim19Part04
import all C8Late29Rim19Part05
import all C8Late29Rim19Part06
import all C8Late29Rim19Part07
import all C8Late29Rim19Part08
import all C8LateProfileBase

namespace Erdos556External.C8LateProfiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem p29_19_0_0 : sliceOK 29 19 [0, 0] 0=true := by
  apply split_slice [0, 0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤8 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_19_0_0_0
  · exact p29_19_0_0_1
  · exact p29_19_0_0_2
  · exact p29_19_0_0_3
  · exact p29_19_0_0_4
  · exact p29_19_0_0_5
  · exact p29_19_0_0_6
  · exact p29_19_0_0_7
  · exact p29_19_0_0_8

private theorem p29_19_0 : sliceOK 29 19 [0] 0=true := by
  apply split_slice [0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤8 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_19_0_0
  · exact p29_19_0_1
  · exact p29_19_0_2
  · exact p29_19_0_3
  · exact p29_19_0_4
  · exact p29_19_0_5
  · exact p29_19_0_6
  · exact p29_19_0_7
  · exact p29_19_0_8

private theorem p29_19_1 : sliceOK 29 19 [1] 1=true := by
  apply split_slice [1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤8 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_19_1_1
  · exact p29_19_1_2
  · exact p29_19_1_3
  · exact p29_19_1_4
  · exact p29_19_1_5
  · exact p29_19_1_6
  · exact p29_19_1_7
  · exact p29_19_1_8

theorem whole29Rim19 : sliceOK 29 19 [] 0=true := by
  apply split_slice [] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤8 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_19_0
  · exact p29_19_1
  · exact p29_19_2
  · exact p29_19_3
  · exact p29_19_4
  · exact p29_19_5
  · exact p29_19_6
  · exact p29_19_7
  · exact p29_19_8

end Erdos556External.C8LateProfiles
