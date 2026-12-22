module
import all TeamC26CutRows

namespace Erdos556External.TeamC26CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem band0 : ∀ s : Fin 52, TeamC26CutRows.row s.val=true := by decide +kernel
end Erdos556External.TeamC26CutBands
