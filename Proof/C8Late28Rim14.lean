module
import all C8Late28Rim14Part01
import all C8Late28Rim14Part02
import all C8Late28Rim14Part03
import all C8Late28Rim14Part04
import all C8Late28Rim14Part05
import all C8Late28Rim14Part06
import all C8Late28Rim14Part07
import all C8Late28Rim14Part08
import all C8LateProfileBase

namespace Erdos556External.C8LateProfiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem p28_14_0_0_0_0 : sliceOK 28 14 [0, 0, 0, 0] 0=true := by
  apply split_slice [0, 0, 0, 0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤6 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p28_14_0_0_0_0_0
  · exact p28_14_0_0_0_0_1
  · exact p28_14_0_0_0_0_2
  · exact p28_14_0_0_0_0_3
  · exact p28_14_0_0_0_0_4
  · exact p28_14_0_0_0_0_5
  · exact p28_14_0_0_0_0_6

private theorem p28_14_0_0_0 : sliceOK 28 14 [0, 0, 0] 0=true := by
  apply split_slice [0, 0, 0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤6 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p28_14_0_0_0_0
  · exact p28_14_0_0_0_1
  · exact p28_14_0_0_0_2
  · exact p28_14_0_0_0_3
  · exact p28_14_0_0_0_4
  · exact p28_14_0_0_0_5
  · exact p28_14_0_0_0_6

private theorem p28_14_0_0 : sliceOK 28 14 [0, 0] 0=true := by
  apply split_slice [0, 0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤6 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p28_14_0_0_0
  · exact p28_14_0_0_1
  · exact p28_14_0_0_2
  · exact p28_14_0_0_3
  · exact p28_14_0_0_4
  · exact p28_14_0_0_5
  · exact p28_14_0_0_6

private theorem p28_14_0 : sliceOK 28 14 [0] 0=true := by
  apply split_slice [0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤6 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p28_14_0_0
  · exact p28_14_0_1
  · exact p28_14_0_2
  · exact p28_14_0_3
  · exact p28_14_0_4
  · exact p28_14_0_5
  · exact p28_14_0_6

private theorem p28_14_1 : sliceOK 28 14 [1] 1=true := by
  apply split_slice [1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤6 at hi
  have allowed : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p28_14_1_1
  · exact p28_14_1_2
  · exact p28_14_1_3
  · exact p28_14_1_4
  · exact p28_14_1_5
  · exact p28_14_1_6

theorem whole28Rim14 : sliceOK 28 14 [] 0=true := by
  apply split_slice [] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤6 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p28_14_0
  · exact p28_14_1
  · exact p28_14_2
  · exact p28_14_3
  · exact p28_14_4
  · exact p28_14_5
  · exact p28_14_6

end Erdos556External.C8LateProfiles
