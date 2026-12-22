module
import all C8Late29Rim21Part01
import all C8Late29Rim21Part02
import all C8Late29Rim21Part03
import all C8Late29Rim21Part04
import all C8LateProfileBase

namespace Erdos556External.C8LateProfiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem p29_21_0 : sliceOK 29 21 [0] 0=true := by
  apply split_slice [0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤9 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_21_0_0
  · exact p29_21_0_1
  · exact p29_21_0_2
  · exact p29_21_0_3
  · exact p29_21_0_4
  · exact p29_21_0_5
  · exact p29_21_0_6
  · exact p29_21_0_7
  · exact p29_21_0_8
  · exact p29_21_0_9

theorem whole29Rim21 : sliceOK 29 21 [] 0=true := by
  apply split_slice [] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤9 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p29_21_0
  · exact p29_21_1
  · exact p29_21_2
  · exact p29_21_3
  · exact p29_21_4
  · exact p29_21_5
  · exact p29_21_6
  · exact p29_21_7
  · exact p29_21_8
  · exact p29_21_9

end Erdos556External.C8LateProfiles
