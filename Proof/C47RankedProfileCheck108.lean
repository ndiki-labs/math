module
import all C47RankedProfileChecks

namespace Erdos556External.C47RankedProfileCheck108
open C47RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 108≤s) (hi : s≤113) : verified s=true := by
  have cases : s=108 ∨ s=109 ∨ s=110 ∨ s=111 ∨ s=112 ∨ s=113 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C47RankedProfileCheck108
