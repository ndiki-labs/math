module
import all C43RankedProfileChecks

namespace Erdos556External.C43RankedProfileCheck157
open C43RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 157≤s) (hi : s≤166) : verified s=true := by
  have cases : s=157 ∨ s=158 ∨ s=159 ∨ s=160 ∨ s=161 ∨ s=162 ∨ s=163 ∨ s=164 ∨ s=165 ∨ s=166 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C43RankedProfileCheck157
