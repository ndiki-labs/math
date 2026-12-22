module
import all C45RankedProfileChecks

namespace Erdos556External.C45RankedProfileCheck162
open C45RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 162≤s) (hi : s≤171) : verified s=true := by
  have cases : s=162 ∨ s=163 ∨ s=164 ∨ s=165 ∨ s=166 ∨ s=167 ∨ s=168 ∨ s=169 ∨ s=170 ∨ s=171 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C45RankedProfileCheck162
