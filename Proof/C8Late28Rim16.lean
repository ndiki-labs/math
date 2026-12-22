module
import all C8Late28Rim16Part01
import all C8Late28Rim16Part02
import all C8Late28Rim16Part03
import all C8Late28Rim16Part04
import all C8LateProfileBase

namespace Erdos556External.C8LateProfiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem p28_16_0_0 : sliceOK 28 16 [0, 0] 0=true := by
  apply split_slice [0, 0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤6 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p28_16_0_0_0
  · exact p28_16_0_0_1
  · exact p28_16_0_0_2
  · exact p28_16_0_0_3
  · exact p28_16_0_0_4
  · exact p28_16_0_0_5
  · exact p28_16_0_0_6

private theorem p28_16_0 : sliceOK 28 16 [0] 0=true := by
  apply split_slice [0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤6 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p28_16_0_0
  · exact p28_16_0_1
  · exact p28_16_0_2
  · exact p28_16_0_3
  · exact p28_16_0_4
  · exact p28_16_0_5
  · exact p28_16_0_6

theorem whole28Rim16 : sliceOK 28 16 [] 0=true := by
  apply split_slice [] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤6 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p28_16_0
  · exact p28_16_1
  · exact p28_16_2
  · exact p28_16_3
  · exact p28_16_4
  · exact p28_16_5
  · exact p28_16_6

end Erdos556External.C8LateProfiles
