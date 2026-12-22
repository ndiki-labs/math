module
import all C37RankedProfileChecks

namespace Erdos556External.C37RankedProfileCheck73
open C37RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 73≤s) (hi : s≤80) : verified s=true := by
  have cases : s=73 ∨ s=74 ∨ s=75 ∨ s=76 ∨ s=77 ∨ s=78 ∨ s=79 ∨ s=80 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C37RankedProfileCheck73
