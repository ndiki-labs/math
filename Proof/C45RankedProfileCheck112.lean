module
import all C45RankedProfileChecks

namespace Erdos556External.C45RankedProfileCheck112
open C45RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 112≤s) (hi : s≤121) : verified s=true := by
  have cases : s=112 ∨ s=113 ∨ s=114 ∨ s=115 ∨ s=116 ∨ s=117 ∨ s=118 ∨ s=119 ∨ s=120 ∨ s=121 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C45RankedProfileCheck112
