module
import all C47RankedProfileChecks

namespace Erdos556External.C47RankedProfileCheck126
open C47RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 126≤s) (hi : s≤131) : verified s=true := by
  have cases : s=126 ∨ s=127 ∨ s=128 ∨ s=129 ∨ s=130 ∨ s=131 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C47RankedProfileCheck126
