module
import all C37RankedProfileChecks

namespace Erdos556External.C37RankedProfileCheck145
open C37RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 145≤s) (hi : s≤145) : verified s=true := by
  have cases : s=145 := by omega
  rcases cases with rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C37RankedProfileCheck145
