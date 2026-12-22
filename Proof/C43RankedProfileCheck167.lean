module
import all C43RankedProfileChecks

namespace Erdos556External.C43RankedProfileCheck167
open C43RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 167≤s) (hi : s≤169) : verified s=true := by
  have cases : s=167 ∨ s=168 ∨ s=169 := by omega
  rcases cases with rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C43RankedProfileCheck167
