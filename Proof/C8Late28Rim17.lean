module
import all C8Late28Rim17Part01
import all C8Late28Rim17Part02
import all C8Late28Rim17Part03
import all C8Late28Rim17Part04
import all C8Late28Rim17Part05
import all C8Late28Rim17Part06
import all C8Late28Rim17Part07
import all C8LateProfileBase

namespace Erdos556External.C8LateProfiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem p28_17_0_0 : sliceOK 28 17 [0, 0] 0=true := by
  apply split_slice [0, 0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤7 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p28_17_0_0_0
  · exact p28_17_0_0_1
  · exact p28_17_0_0_2
  · exact p28_17_0_0_3
  · exact p28_17_0_0_4
  · exact p28_17_0_0_5
  · exact p28_17_0_0_6
  · exact p28_17_0_0_7

private theorem p28_17_0 : sliceOK 28 17 [0] 0=true := by
  apply split_slice [0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤7 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p28_17_0_0
  · exact p28_17_0_1
  · exact p28_17_0_2
  · exact p28_17_0_3
  · exact p28_17_0_4
  · exact p28_17_0_5
  · exact p28_17_0_6
  · exact p28_17_0_7

private theorem p28_17_1 : sliceOK 28 17 [1] 1=true := by
  apply split_slice [1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤7 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p28_17_1_1
  · exact p28_17_1_2
  · exact p28_17_1_3
  · exact p28_17_1_4
  · exact p28_17_1_5
  · exact p28_17_1_6
  · exact p28_17_1_7

theorem whole28Rim17 : sliceOK 28 17 [] 0=true := by
  apply split_slice [] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤7 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p28_17_0
  · exact p28_17_1
  · exact p28_17_2
  · exact p28_17_3
  · exact p28_17_4
  · exact p28_17_5
  · exact p28_17_6
  · exact p28_17_7

end Erdos556External.C8LateProfiles
