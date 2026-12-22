module
import all C49RankedProfileChecks

namespace Erdos556External.C49RankedProfileCheck100

open C49RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 100≤s) (hi : s≤115) : verified s=true := by
  have cases : s=100 ∨ s=101 ∨ s=102 ∨ s=103 ∨ s=104 ∨ s=105 ∨ s=106 ∨ s=107 ∨ s=108 ∨ s=109 ∨ s=110 ∨ s=111 ∨ s=112 ∨ s=113 ∨ s=114 ∨ s=115 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C49RankedProfileCheck100
