module
import all C39RankedProfileChecks

namespace Erdos556External.C39RankedProfileCheck149
open C39RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 149≤s) (hi : s≤153) : verified s=true := by
  have cases : s=149 ∨ s=150 ∨ s=151 ∨ s=152 ∨ s=153 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C39RankedProfileCheck149
