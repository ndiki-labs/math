module
import all C49RankedProfileChecks

namespace Erdos556External.C49RankedProfileCheck164

open C49RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 164≤s) (hi : s≤179) : verified s=true := by
  have cases : s=164 ∨ s=165 ∨ s=166 ∨ s=167 ∨ s=168 ∨ s=169 ∨ s=170 ∨ s=171 ∨ s=172 ∨ s=173 ∨ s=174 ∨ s=175 ∨ s=176 ∨ s=177 ∨ s=178 ∨ s=179 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C49RankedProfileCheck164
