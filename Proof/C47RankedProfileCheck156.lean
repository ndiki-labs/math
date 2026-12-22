module
import all C47RankedProfileChecks

namespace Erdos556External.C47RankedProfileCheck156
open C47RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 156≤s) (hi : s≤161) : verified s=true := by
  have cases : s=156 ∨ s=157 ∨ s=158 ∨ s=159 ∨ s=160 ∨ s=161 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C47RankedProfileCheck156
