module
import all C39RankedProfileChecks

namespace Erdos556External.C39RankedProfileCheck77
open C39RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 77≤s) (hi : s≤84) : verified s=true := by
  have cases : s=77 ∨ s=78 ∨ s=79 ∨ s=80 ∨ s=81 ∨ s=82 ∨ s=83 ∨ s=84 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C39RankedProfileCheck77
