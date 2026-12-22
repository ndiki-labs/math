module
import all C37RankedProfileChecks

namespace Erdos556External.C37RankedProfileCheck113
open C37RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 113≤s) (hi : s≤120) : verified s=true := by
  have cases : s=113 ∨ s=114 ∨ s=115 ∨ s=116 ∨ s=117 ∨ s=118 ∨ s=119 ∨ s=120 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C37RankedProfileCheck113
