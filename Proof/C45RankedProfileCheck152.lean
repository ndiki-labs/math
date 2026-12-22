module
import all C45RankedProfileChecks

namespace Erdos556External.C45RankedProfileCheck152
open C45RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 152≤s) (hi : s≤161) : verified s=true := by
  have cases : s=152 ∨ s=153 ∨ s=154 ∨ s=155 ∨ s=156 ∨ s=157 ∨ s=158 ∨ s=159 ∨ s=160 ∨ s=161 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C45RankedProfileCheck152
