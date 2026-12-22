module
import all C8Late28Rim15Part01
import all C8Late28Rim15Part02
import all C8Late28Rim15Part03
import all C8Late28Rim15Part04
import all C8Late28Rim15Part05
import all C8Late28Rim15Part06
import all C8LateProfileBase

namespace Erdos556External.C8LateProfiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem p28_15_0_0_0 : sliceOK 28 15 [0, 0, 0] 0=true := by
  apply split_slice [0, 0, 0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤6 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p28_15_0_0_0_0
  · exact p28_15_0_0_0_1
  · exact p28_15_0_0_0_2
  · exact p28_15_0_0_0_3
  · exact p28_15_0_0_0_4
  · exact p28_15_0_0_0_5
  · exact p28_15_0_0_0_6

private theorem p28_15_0_0 : sliceOK 28 15 [0, 0] 0=true := by
  apply split_slice [0, 0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤6 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p28_15_0_0_0
  · exact p28_15_0_0_1
  · exact p28_15_0_0_2
  · exact p28_15_0_0_3
  · exact p28_15_0_0_4
  · exact p28_15_0_0_5
  · exact p28_15_0_0_6

private theorem p28_15_0 : sliceOK 28 15 [0] 0=true := by
  apply split_slice [0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤6 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p28_15_0_0
  · exact p28_15_0_1
  · exact p28_15_0_2
  · exact p28_15_0_3
  · exact p28_15_0_4
  · exact p28_15_0_5
  · exact p28_15_0_6

theorem whole28Rim15 : sliceOK 28 15 [] 0=true := by
  apply split_slice [] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤6 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p28_15_0
  · exact p28_15_1
  · exact p28_15_2
  · exact p28_15_3
  · exact p28_15_4
  · exact p28_15_5
  · exact p28_15_6

end Erdos556External.C8LateProfiles
