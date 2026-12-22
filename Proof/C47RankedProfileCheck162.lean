module
import all C47RankedProfileChecks

namespace Erdos556External.C47RankedProfileCheck162
open C47RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 162≤s) (hi : s≤167) : verified s=true := by
  have cases : s=162 ∨ s=163 ∨ s=164 ∨ s=165 ∨ s=166 ∨ s=167 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C47RankedProfileCheck162
