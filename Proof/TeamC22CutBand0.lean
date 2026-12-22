module
import all TeamC22CutRows

namespace Erdos556External.TeamC22CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem band0 : ∀ s : Fin 44, TeamC22CutRows.row s.val=true := by decide +kernel
end Erdos556External.TeamC22CutBands
