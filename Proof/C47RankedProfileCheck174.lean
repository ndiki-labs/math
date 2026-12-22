module
import all C47RankedProfileChecks

namespace Erdos556External.C47RankedProfileCheck174
open C47RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 174≤s) (hi : s≤179) : verified s=true := by
  have cases : s=174 ∨ s=175 ∨ s=176 ∨ s=177 ∨ s=178 ∨ s=179 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C47RankedProfileCheck174
