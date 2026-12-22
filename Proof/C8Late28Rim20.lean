module
import all C8Late28Rim20Part01
import all C8Late28Rim20Part02
import all C8LateProfileBase

namespace Erdos556External.C8LateProfiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem whole28Rim20 : sliceOK 28 20 [] 0=true := by
  apply split_slice [] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤8 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p28_20_0
  · exact p28_20_1
  · exact p28_20_2
  · exact p28_20_3
  · exact p28_20_4
  · exact p28_20_5
  · exact p28_20_6
  · exact p28_20_7
  · exact p28_20_8

end Erdos556External.C8LateProfiles
