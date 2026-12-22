module
import all C41RankedProfileChecks

namespace Erdos556External.C41RankedProfileCheck145
open C41RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 145≤s) (hi : s≤152) : verified s=true := by
  have cases : s=145 ∨ s=146 ∨ s=147 ∨ s=148 ∨ s=149 ∨ s=150 ∨ s=151 ∨ s=152 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C41RankedProfileCheck145
