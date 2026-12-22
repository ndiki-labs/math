module
import all C8Order27Profile14Part01
import all C8Order27Profile14Part02
import all C8Order27Profile14Part03
import all C8Order27Profile14Part04
import all C8Order27Profile14Part05
import all C8Order27Profile14Part06
import all C8Order27ProfileBase

namespace Erdos556External.C8Order27Profiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem p14_0_0_0 : sliceOK 14 [0, 0, 0] 0=true := by
  apply split_slice [0, 0, 0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤6 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p14_0_0_0_0
  · exact p14_0_0_0_1
  · exact p14_0_0_0_2
  · exact p14_0_0_0_3
  · exact p14_0_0_0_4
  · exact p14_0_0_0_5
  · exact p14_0_0_0_6

private theorem p14_0_0 : sliceOK 14 [0, 0] 0=true := by
  apply split_slice [0, 0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤6 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p14_0_0_0
  · exact p14_0_0_1
  · exact p14_0_0_2
  · exact p14_0_0_3
  · exact p14_0_0_4
  · exact p14_0_0_5
  · exact p14_0_0_6

private theorem p14_0 : sliceOK 14 [0] 0=true := by
  apply split_slice [0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤6 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p14_0_0
  · exact p14_0_1
  · exact p14_0_2
  · exact p14_0_3
  · exact p14_0_4
  · exact p14_0_5
  · exact p14_0_6

theorem whole14 : sliceOK 14 [] 0=true := by
  apply split_slice [] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤6 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p14_0
  · exact p14_1
  · exact p14_2
  · exact p14_3
  · exact p14_4
  · exact p14_5
  · exact p14_6

end Erdos556External.C8Order27Profiles
