module
import all Odd27Strong13FiveLeafChecks

namespace Erdos556External.Odd27Strong13FiveLeafChecks
open Even21FiveRecruitLeaf (leafPlans)
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem at24 : check 24=true := by decide +kernel
theorem at28 : check 28=true := by decide +kernel
theorem at32 : check 32=true := by decide +kernel

end Erdos556External.Odd27Strong13FiveLeafChecks
