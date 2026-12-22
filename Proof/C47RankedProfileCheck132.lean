module
import all C47RankedProfileChecks

namespace Erdos556External.C47RankedProfileCheck132
open C47RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 132≤s) (hi : s≤137) : verified s=true := by
  have cases : s=132 ∨ s=133 ∨ s=134 ∨ s=135 ∨ s=136 ∨ s=137 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C47RankedProfileCheck132
