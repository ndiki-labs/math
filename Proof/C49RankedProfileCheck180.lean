module
import all C49RankedProfileChecks

namespace Erdos556External.C49RankedProfileCheck180

open C49RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 180≤s) (hi : s≤193) : verified s=true := by
  have cases : s=180 ∨ s=181 ∨ s=182 ∨ s=183 ∨ s=184 ∨ s=185 ∨ s=186 ∨ s=187 ∨ s=188 ∨ s=189 ∨ s=190 ∨ s=191 ∨ s=192 ∨ s=193 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C49RankedProfileCheck180
