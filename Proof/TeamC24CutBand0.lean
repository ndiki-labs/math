module
import all TeamC24CutRows

namespace Erdos556External.TeamC24CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem band0 : ∀ s : Fin 48, TeamC24CutRows.row s.val=true := by decide +kernel
end Erdos556External.TeamC24CutBands
