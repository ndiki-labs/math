module
import all C47RankedProfileChecks

namespace Erdos556External.C47RankedProfileCheck138
open C47RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 138≤s) (hi : s≤143) : verified s=true := by
  have cases : s=138 ∨ s=139 ∨ s=140 ∨ s=141 ∨ s=142 ∨ s=143 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C47RankedProfileCheck138
