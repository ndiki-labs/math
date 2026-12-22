module
import all C43RankedProfileChecks

namespace Erdos556External.C43RankedProfileCheck127
open C43RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 127≤s) (hi : s≤136) : verified s=true := by
  have cases : s=127 ∨ s=128 ∨ s=129 ∨ s=130 ∨ s=131 ∨ s=132 ∨ s=133 ∨ s=134 ∨ s=135 ∨ s=136 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C43RankedProfileCheck127
