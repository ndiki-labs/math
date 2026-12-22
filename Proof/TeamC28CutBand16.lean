module
import all TeamC28CutRows

namespace Erdos556External
set_option maxRecDepth 32768
set_option maxHeartbeats 0

namespace TeamC28CutBand16
theorem at16 : FiniteBooleanRows.slice 110 4 TeamC28CutRows.row 16 = true := by
  decide +kernel

theorem at17 : FiniteBooleanRows.slice 110 4 TeamC28CutRows.row 17 = true := by
  decide +kernel

end TeamC28CutBand16
end Erdos556External
