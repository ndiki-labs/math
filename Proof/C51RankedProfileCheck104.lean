module
import all C51RankedProfileChecks

namespace Erdos556External.C51RankedProfileCheck104

open C51RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 104≤s) (hi : s≤119) : verified s=true := by
  have cases : s=104 ∨ s=105 ∨ s=106 ∨ s=107 ∨ s=108 ∨ s=109 ∨ s=110 ∨ s=111 ∨ s=112 ∨ s=113 ∨ s=114 ∨ s=115 ∨ s=116 ∨ s=117 ∨ s=118 ∨ s=119 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C51RankedProfileCheck104
