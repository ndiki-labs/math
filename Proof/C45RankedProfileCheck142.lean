module
import all C45RankedProfileChecks

namespace Erdos556External.C45RankedProfileCheck142
open C45RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 142≤s) (hi : s≤151) : verified s=true := by
  have cases : s=142 ∨ s=143 ∨ s=144 ∨ s=145 ∨ s=146 ∨ s=147 ∨ s=148 ∨ s=149 ∨ s=150 ∨ s=151 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C45RankedProfileCheck142
