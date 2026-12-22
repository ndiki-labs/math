module
import all C39RankedProfileChecks

namespace Erdos556External.C39RankedProfileCheck117
open C39RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 117≤s) (hi : s≤124) : verified s=true := by
  have cases : s=117 ∨ s=118 ∨ s=119 ∨ s=120 ∨ s=121 ∨ s=122 ∨ s=123 ∨ s=124 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C39RankedProfileCheck117
