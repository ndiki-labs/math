module
import all C8Order27Profile12Part01
import all C8Order27Profile12Part02
import all C8Order27Profile12Part03
import all C8Order27ProfileBase

namespace Erdos556External.C8Order27Profiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem p12_0_0 : sliceOK 12 [0, 0] 0=true := by
  apply split_slice [0, 0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤5 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p12_0_0_0
  · exact p12_0_0_1
  · exact p12_0_0_2
  · exact p12_0_0_3
  · exact p12_0_0_4
  · exact p12_0_0_5

private theorem p12_0 : sliceOK 12 [0] 0=true := by
  apply split_slice [0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤5 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p12_0_0
  · exact p12_0_1
  · exact p12_0_2
  · exact p12_0_3
  · exact p12_0_4
  · exact p12_0_5

theorem whole12 : sliceOK 12 [] 0=true := by
  apply split_slice [] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤5 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p12_0
  · exact p12_1
  · exact p12_2
  · exact p12_3
  · exact p12_4
  · exact p12_5

end Erdos556External.C8Order27Profiles
