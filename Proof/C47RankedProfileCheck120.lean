module
import all C47RankedProfileChecks

namespace Erdos556External.C47RankedProfileCheck120
open C47RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 120≤s) (hi : s≤125) : verified s=true := by
  have cases : s=120 ∨ s=121 ∨ s=122 ∨ s=123 ∨ s=124 ∨ s=125 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C47RankedProfileCheck120
