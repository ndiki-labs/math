module
import all C41RankedProfileChecks

namespace Erdos556External.C41RankedProfileCheck121
open C41RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 121≤s) (hi : s≤128) : verified s=true := by
  have cases : s=121 ∨ s=122 ∨ s=123 ∨ s=124 ∨ s=125 ∨ s=126 ∨ s=127 ∨ s=128 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C41RankedProfileCheck121
