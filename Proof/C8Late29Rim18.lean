module
import all C8Late29Rim18Part01
import all C8Late29Rim18Part02
import all C8Late29Rim18Part03
import all C8LateProfileBase

namespace Erdos556External.C8LateProfiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem p29_18_0 : sliceOK 29 18 [0] 0=true := by
  apply split_slice [0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤6 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_18_0_0
  · exact p29_18_0_1
  · exact p29_18_0_2
  · exact p29_18_0_3
  · exact p29_18_0_4
  · exact p29_18_0_5
  · exact p29_18_0_6

theorem whole29Rim18 : sliceOK 29 18 [] 0=true := by
  apply split_slice [] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤6 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_18_0
  · exact p29_18_1
  · exact p29_18_2
  · exact p29_18_3
  · exact p29_18_4
  · exact p29_18_5
  · exact p29_18_6

end Erdos556External.C8LateProfiles
