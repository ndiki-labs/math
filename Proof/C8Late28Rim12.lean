module
import all C8Late28Rim12Part01
import all C8Late28Rim12Part02
import all C8Late28Rim12Part03
import all C8Late28Rim12Part04
import all C8LateProfileBase

namespace Erdos556External.C8LateProfiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem p28_12_0_0_0 : sliceOK 28 12 [0, 0, 0] 0=true := by
  apply split_slice [0, 0, 0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤5 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p28_12_0_0_0_0
  · exact p28_12_0_0_0_1
  · exact p28_12_0_0_0_2
  · exact p28_12_0_0_0_3
  · exact p28_12_0_0_0_4
  · exact p28_12_0_0_0_5

private theorem p28_12_0_0 : sliceOK 28 12 [0, 0] 0=true := by
  apply split_slice [0, 0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤5 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p28_12_0_0_0
  · exact p28_12_0_0_1
  · exact p28_12_0_0_2
  · exact p28_12_0_0_3
  · exact p28_12_0_0_4
  · exact p28_12_0_0_5

private theorem p28_12_0 : sliceOK 28 12 [0] 0=true := by
  apply split_slice [0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤5 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p28_12_0_0
  · exact p28_12_0_1
  · exact p28_12_0_2
  · exact p28_12_0_3
  · exact p28_12_0_4
  · exact p28_12_0_5

theorem whole28Rim12 : sliceOK 28 12 [] 0=true := by
  apply split_slice [] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤5 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p28_12_0
  · exact p28_12_1
  · exact p28_12_2
  · exact p28_12_3
  · exact p28_12_4
  · exact p28_12_5

end Erdos556External.C8LateProfiles
