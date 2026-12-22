module
import all C39RankedProfileChecks

namespace Erdos556External.C39RankedProfileCheck125
open C39RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 125≤s) (hi : s≤132) : verified s=true := by
  have cases : s=125 ∨ s=126 ∨ s=127 ∨ s=128 ∨ s=129 ∨ s=130 ∨ s=131 ∨ s=132 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C39RankedProfileCheck125
