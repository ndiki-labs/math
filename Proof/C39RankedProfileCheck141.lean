module
import all C39RankedProfileChecks

namespace Erdos556External.C39RankedProfileCheck141
open C39RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 141≤s) (hi : s≤148) : verified s=true := by
  have cases : s=141 ∨ s=142 ∨ s=143 ∨ s=144 ∨ s=145 ∨ s=146 ∨ s=147 ∨ s=148 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C39RankedProfileCheck141
