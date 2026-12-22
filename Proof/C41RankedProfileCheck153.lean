module
import all C41RankedProfileChecks

namespace Erdos556External.C41RankedProfileCheck153
open C41RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 153≤s) (hi : s≤160) : verified s=true := by
  have cases : s=153 ∨ s=154 ∨ s=155 ∨ s=156 ∨ s=157 ∨ s=158 ∨ s=159 ∨ s=160 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C41RankedProfileCheck153
