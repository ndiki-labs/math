module
import all C47RankedProfileChecks

namespace Erdos556External.C47RankedProfileCheck114
open C47RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 114≤s) (hi : s≤119) : verified s=true := by
  have cases : s=114 ∨ s=115 ∨ s=116 ∨ s=117 ∨ s=118 ∨ s=119 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C47RankedProfileCheck114
