module
import all Odd27Strong13FiveLeafChecks

namespace Erdos556External.Odd27Strong13FiveLeafChecks
open Even21FiveRecruitLeaf (leafPlans)
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem at12 : check 12=true := by decide +kernel
theorem at16 : check 16=true := by decide +kernel
theorem at20 : check 20=true := by decide +kernel

end Erdos556External.Odd27Strong13FiveLeafChecks
