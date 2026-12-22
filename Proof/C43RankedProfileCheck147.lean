module
import all C43RankedProfileChecks

namespace Erdos556External.C43RankedProfileCheck147
open C43RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 147≤s) (hi : s≤156) : verified s=true := by
  have cases : s=147 ∨ s=148 ∨ s=149 ∨ s=150 ∨ s=151 ∨ s=152 ∨ s=153 ∨ s=154 ∨ s=155 ∨ s=156 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C43RankedProfileCheck147
