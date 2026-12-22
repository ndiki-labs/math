module
import all C43RankedProfileChecks

namespace Erdos556External.C43RankedProfileCheck107
open C43RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 107≤s) (hi : s≤116) : verified s=true := by
  have cases : s=107 ∨ s=108 ∨ s=109 ∨ s=110 ∨ s=111 ∨ s=112 ∨ s=113 ∨ s=114 ∨ s=115 ∨ s=116 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C43RankedProfileCheck107
