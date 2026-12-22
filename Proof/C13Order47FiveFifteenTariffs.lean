module
import all C13Order47FiveFifteenNumbers

namespace Erdos556External.C13Order47FiveFifteenNumbers
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem cases : ∀ c : Fin 64,C13Order45MaxChord.skip c.val≤5 →
    PaidBy (25+chordCap c.val+fee c.val) (base (some (shape c.val))) (reached (some (shape c.val))) := by
  intro c
  fin_cases c <;> decide +kernel


#print axioms cases
end Erdos556External.C13Order47FiveFifteenNumbers
