module
import all C51RankedProfileChecks

namespace Erdos556External.C51RankedProfileCheck168

open C51RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 168≤s) (hi : s≤184) : verified s=true := by
  have cases : s=168 ∨ s=169 ∨ s=170 ∨ s=171 ∨ s=172 ∨ s=173 ∨ s=174 ∨ s=175 ∨ s=176 ∨ s=177 ∨ s=178 ∨ s=179 ∨ s=180 ∨ s=181 ∨ s=182 ∨ s=183 ∨ s=184 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C51RankedProfileCheck168
