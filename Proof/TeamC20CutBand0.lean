module
import all TeamC20CutRows

namespace Erdos556External.TeamC20CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem band0 : ∀ s : Fin 40, TeamC20CutRows.row s.val=true := by decide +kernel
end Erdos556External.TeamC20CutBands
