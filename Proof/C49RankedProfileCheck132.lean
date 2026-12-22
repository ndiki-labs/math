module
import all C49RankedProfileChecks

namespace Erdos556External.C49RankedProfileCheck132

open C49RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 132≤s) (hi : s≤147) : verified s=true := by
  have cases : s=132 ∨ s=133 ∨ s=134 ∨ s=135 ∨ s=136 ∨ s=137 ∨ s=138 ∨ s=139 ∨ s=140 ∨ s=141 ∨ s=142 ∨ s=143 ∨ s=144 ∨ s=145 ∨ s=146 ∨ s=147 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C49RankedProfileCheck132
