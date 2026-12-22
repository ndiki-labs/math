module
import all TeamC28CutRows

namespace Erdos556External
set_option maxRecDepth 32768
set_option maxHeartbeats 0

namespace TeamC28CutBand14
theorem at14 : FiniteBooleanRows.slice 110 4 TeamC28CutRows.row 14 = true := by
  decide +kernel

theorem at15 : FiniteBooleanRows.slice 110 4 TeamC28CutRows.row 15 = true := by
  decide +kernel

end TeamC28CutBand14
end Erdos556External
