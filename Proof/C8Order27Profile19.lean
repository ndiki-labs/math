module
import all C8Order27Profile19Part01
import all C8Order27Profile19Part02
import all C8Order27ProfileBase

namespace Erdos556External.C8Order27Profiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem whole19 : sliceOK 19 [] 0=true := by
  apply split_slice [] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤8 at hi
  have allowed : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by omega
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p19_0
  · exact p19_1
  · exact p19_2
  · exact p19_3
  · exact p19_4
  · exact p19_5
  · exact p19_6
  · exact p19_7
  · exact p19_8

end Erdos556External.C8Order27Profiles
