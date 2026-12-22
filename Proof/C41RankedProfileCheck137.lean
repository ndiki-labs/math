module
import all C41RankedProfileChecks

namespace Erdos556External.C41RankedProfileCheck137
open C41RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 137≤s) (hi : s≤144) : verified s=true := by
  have cases : s=137 ∨ s=138 ∨ s=139 ∨ s=140 ∨ s=141 ∨ s=142 ∨ s=143 ∨ s=144 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C41RankedProfileCheck137
