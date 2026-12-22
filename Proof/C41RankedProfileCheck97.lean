module
import all C41RankedProfileChecks

namespace Erdos556External.C41RankedProfileCheck97
open C41RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 97≤s) (hi : s≤104) : verified s=true := by
  have cases : s=97 ∨ s=98 ∨ s=99 ∨ s=100 ∨ s=101 ∨ s=102 ∨ s=103 ∨ s=104 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C41RankedProfileCheck97
