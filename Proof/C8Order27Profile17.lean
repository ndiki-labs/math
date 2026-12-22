module
import all C8Order27Profile17Part01
import all C8Order27Profile17Part02
import all C8Order27Profile17Part03
import all C8Order27Profile17Part04
import all C8Order27ProfileBase

namespace Erdos556External.C8Order27Profiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem p17_0 : sliceOK 17 [0] 0=true := by
  apply split_slice [0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤7 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p17_0_0
  · exact p17_0_1
  · exact p17_0_2
  · exact p17_0_3
  · exact p17_0_4
  · exact p17_0_5
  · exact p17_0_6
  · exact p17_0_7

theorem whole17 : sliceOK 17 [] 0=true := by
  apply split_slice [] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤7 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p17_0
  · exact p17_1
  · exact p17_2
  · exact p17_3
  · exact p17_4
  · exact p17_5
  · exact p17_6
  · exact p17_7

end Erdos556External.C8Order27Profiles
