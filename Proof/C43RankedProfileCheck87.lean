module
import all C43RankedProfileChecks

namespace Erdos556External.C43RankedProfileCheck87
open C43RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 87≤s) (hi : s≤96) : verified s=true := by
  have cases : s=87 ∨ s=88 ∨ s=89 ∨ s=90 ∨ s=91 ∨ s=92 ∨ s=93 ∨ s=94 ∨ s=95 ∨ s=96 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C43RankedProfileCheck87
