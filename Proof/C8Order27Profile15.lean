module
import all C8Order27Profile15Part01
import all C8Order27Profile15Part02
import all C8Order27Profile15Part03
import all C8Order27Profile15Part04
import all C8Order27ProfileBase

namespace Erdos556External.C8Order27Profiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem p15_0_0 : sliceOK 15 [0, 0] 0=true := by
  apply split_slice [0, 0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤6 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p15_0_0_0
  · exact p15_0_0_1
  · exact p15_0_0_2
  · exact p15_0_0_3
  · exact p15_0_0_4
  · exact p15_0_0_5
  · exact p15_0_0_6

private theorem p15_0 : sliceOK 15 [0] 0=true := by
  apply split_slice [0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤6 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p15_0_0
  · exact p15_0_1
  · exact p15_0_2
  · exact p15_0_3
  · exact p15_0_4
  · exact p15_0_5
  · exact p15_0_6

theorem whole15 : sliceOK 15 [] 0=true := by
  apply split_slice [] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤6 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p15_0
  · exact p15_1
  · exact p15_2
  · exact p15_3
  · exact p15_4
  · exact p15_5
  · exact p15_6

end Erdos556External.C8Order27Profiles
