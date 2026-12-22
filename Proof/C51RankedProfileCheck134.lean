module
import all C51RankedProfileChecks

namespace Erdos556External.C51RankedProfileCheck134

open C51RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 134≤s) (hi : s≤150) : verified s=true := by
  have cases : s=134 ∨ s=135 ∨ s=136 ∨ s=137 ∨ s=138 ∨ s=139 ∨ s=140 ∨ s=141 ∨ s=142 ∨ s=143 ∨ s=144 ∨ s=145 ∨ s=146 ∨ s=147 ∨ s=148 ∨ s=149 ∨ s=150 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C51RankedProfileCheck134
