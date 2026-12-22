module
import all C47RankedProfileChecks

namespace Erdos556External.C47RankedProfileCheck150
open C47RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 150≤s) (hi : s≤155) : verified s=true := by
  have cases : s=150 ∨ s=151 ∨ s=152 ∨ s=153 ∨ s=154 ∨ s=155 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C47RankedProfileCheck150
