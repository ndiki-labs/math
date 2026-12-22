module
import all C47RankedProfileChecks

namespace Erdos556External.C47RankedProfileCheck144
open C47RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 144≤s) (hi : s≤149) : verified s=true := by
  have cases : s=144 ∨ s=145 ∨ s=146 ∨ s=147 ∨ s=148 ∨ s=149 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C47RankedProfileCheck144
