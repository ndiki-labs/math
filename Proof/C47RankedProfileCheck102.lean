module
import all C47RankedProfileChecks

namespace Erdos556External.C47RankedProfileCheck102
open C47RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 102≤s) (hi : s≤107) : verified s=true := by
  have cases : s=102 ∨ s=103 ∨ s=104 ∨ s=105 ∨ s=106 ∨ s=107 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C47RankedProfileCheck102
