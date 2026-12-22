module
import all C47RankedProfileChecks

namespace Erdos556External.C47RankedProfileCheck96
open C47RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 96≤s) (hi : s≤101) : verified s=true := by
  have cases : s=96 ∨ s=97 ∨ s=98 ∨ s=99 ∨ s=100 ∨ s=101 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C47RankedProfileCheck96
