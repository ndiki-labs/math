module
import all C49RankedProfileChecks

namespace Erdos556External.C49RankedProfileCheck148

open C49RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 148≤s) (hi : s≤163) : verified s=true := by
  have cases : s=148 ∨ s=149 ∨ s=150 ∨ s=151 ∨ s=152 ∨ s=153 ∨ s=154 ∨ s=155 ∨ s=156 ∨ s=157 ∨ s=158 ∨ s=159 ∨ s=160 ∨ s=161 ∨ s=162 ∨ s=163 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C49RankedProfileCheck148
