module
import all C43RankedProfileChecks

namespace Erdos556External.C43RankedProfileCheck117
open C43RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 117≤s) (hi : s≤126) : verified s=true := by
  have cases : s=117 ∨ s=118 ∨ s=119 ∨ s=120 ∨ s=121 ∨ s=122 ∨ s=123 ∨ s=124 ∨ s=125 ∨ s=126 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C43RankedProfileCheck117
