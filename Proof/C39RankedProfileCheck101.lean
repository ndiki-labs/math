module
import all C39RankedProfileChecks

namespace Erdos556External.C39RankedProfileCheck101
open C39RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 101≤s) (hi : s≤108) : verified s=true := by
  have cases : s=101 ∨ s=102 ∨ s=103 ∨ s=104 ∨ s=105 ∨ s=106 ∨ s=107 ∨ s=108 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C39RankedProfileCheck101
