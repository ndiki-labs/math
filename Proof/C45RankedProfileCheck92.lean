module
import all C45RankedProfileChecks

namespace Erdos556External.C45RankedProfileCheck92
open C45RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 92≤s) (hi : s≤101) : verified s=true := by
  have cases : s=92 ∨ s=93 ∨ s=94 ∨ s=95 ∨ s=96 ∨ s=97 ∨ s=98 ∨ s=99 ∨ s=100 ∨ s=101 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C45RankedProfileCheck92
