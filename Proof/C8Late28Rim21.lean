module
import all C8Late28Rim21Part01
import all C8Late28Rim21Part02
import all C8LateProfileBase

namespace Erdos556External.C8LateProfiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem whole28Rim21 : sliceOK 28 21 [] 0=true := by
  apply split_slice [] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤9 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p28_21_0
  · exact p28_21_1
  · exact p28_21_2
  · exact p28_21_3
  · exact p28_21_4
  · exact p28_21_5
  · exact p28_21_6
  · exact p28_21_7
  · exact p28_21_8
  · exact p28_21_9

end Erdos556External.C8LateProfiles
