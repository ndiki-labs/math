module
import all C8Late29Rim20Part01
import all C8Late29Rim20Part02
import all C8Late29Rim20Part03
import all C8Late29Rim20Part04
import all C8LateProfileBase

namespace Erdos556External.C8LateProfiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem p29_20_0 : sliceOK 29 20 [0] 0=true := by
  apply split_slice [0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤8 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_20_0_0
  · exact p29_20_0_1
  · exact p29_20_0_2
  · exact p29_20_0_3
  · exact p29_20_0_4
  · exact p29_20_0_5
  · exact p29_20_0_6
  · exact p29_20_0_7
  · exact p29_20_0_8

theorem whole29Rim20 : sliceOK 29 20 [] 0=true := by
  apply split_slice [] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤8 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_20_0
  · exact p29_20_1
  · exact p29_20_2
  · exact p29_20_3
  · exact p29_20_4
  · exact p29_20_5
  · exact p29_20_6
  · exact p29_20_7
  · exact p29_20_8

end Erdos556External.C8LateProfiles
