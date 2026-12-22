module
import all C8Order27Profile16Part01
import all C8Order27Profile16Part02
import all C8Order27Profile16Part03
import all C8Order27ProfileBase

namespace Erdos556External.C8Order27Profiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem p16_0 : sliceOK 16 [0] 0=true := by
  apply split_slice [0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤6 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p16_0_0
  · exact p16_0_1
  · exact p16_0_2
  · exact p16_0_3
  · exact p16_0_4
  · exact p16_0_5
  · exact p16_0_6

theorem whole16 : sliceOK 16 [] 0=true := by
  apply split_slice [] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤6 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p16_0
  · exact p16_1
  · exact p16_2
  · exact p16_3
  · exact p16_4
  · exact p16_5
  · exact p16_6

end Erdos556External.C8Order27Profiles
