module
import all C8Late29Rim22Part01
import all C8Late29Rim22Part02
import all C8LateProfileBase

namespace Erdos556External.C8LateProfiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem whole29Rim22 : sliceOK 29 22 [] 0=true := by
  apply split_slice [] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤9 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_22_0
  · exact p29_22_1
  · exact p29_22_2
  · exact p29_22_3
  · exact p29_22_4
  · exact p29_22_5
  · exact p29_22_6
  · exact p29_22_7
  · exact p29_22_8
  · exact p29_22_9

end Erdos556External.C8LateProfiles
