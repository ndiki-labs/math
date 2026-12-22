module
import all C51RankedProfileChecks

namespace Erdos556External.C51RankedProfileCheck185

open C51RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 185≤s) (hi : s≤201) : verified s=true := by
  have cases : s=185 ∨ s=186 ∨ s=187 ∨ s=188 ∨ s=189 ∨ s=190 ∨ s=191 ∨ s=192 ∨ s=193 ∨ s=194 ∨ s=195 ∨ s=196 ∨ s=197 ∨ s=198 ∨ s=199 ∨ s=200 ∨ s=201 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C51RankedProfileCheck185
