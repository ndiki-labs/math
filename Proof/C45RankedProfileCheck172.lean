module
import all C45RankedProfileChecks

namespace Erdos556External.C45RankedProfileCheck172
open C45RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 172≤s) (hi : s≤177) : verified s=true := by
  have cases : s=172 ∨ s=173 ∨ s=174 ∨ s=175 ∨ s=176 ∨ s=177 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C45RankedProfileCheck172
