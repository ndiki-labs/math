module
import all C51RankedProfileChecks

namespace Erdos556External.C51RankedProfileCheck151

open C51RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 151≤s) (hi : s≤167) : verified s=true := by
  have cases : s=151 ∨ s=152 ∨ s=153 ∨ s=154 ∨ s=155 ∨ s=156 ∨ s=157 ∨ s=158 ∨ s=159 ∨ s=160 ∨ s=161 ∨ s=162 ∨ s=163 ∨ s=164 ∨ s=165 ∨ s=166 ∨ s=167 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C51RankedProfileCheck151
