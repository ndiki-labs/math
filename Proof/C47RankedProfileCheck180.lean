module
import all C47RankedProfileChecks

namespace Erdos556External.C47RankedProfileCheck180
open C47RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 180≤s) (hi : s≤185) : verified s=true := by
  have cases : s=180 ∨ s=181 ∨ s=182 ∨ s=183 ∨ s=184 ∨ s=185 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C47RankedProfileCheck180
