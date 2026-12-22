module
import all C47RankedProfileChecks

namespace Erdos556External.C47RankedProfileCheck168
open C47RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 168≤s) (hi : s≤173) : verified s=true := by
  have cases : s=168 ∨ s=169 ∨ s=170 ∨ s=171 ∨ s=172 ∨ s=173 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C47RankedProfileCheck168
