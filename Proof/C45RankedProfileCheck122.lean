module
import all C45RankedProfileChecks

namespace Erdos556External.C45RankedProfileCheck122
open C45RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 122≤s) (hi : s≤131) : verified s=true := by
  have cases : s=122 ∨ s=123 ∨ s=124 ∨ s=125 ∨ s=126 ∨ s=127 ∨ s=128 ∨ s=129 ∨ s=130 ∨ s=131 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C45RankedProfileCheck122
