module
import all Odd28StrongFiveLeafChecks

namespace Erdos556External.Odd28StrongFiveLeafChecks
open Even21FiveRecruitLeaf (leafPlans)
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem at0 : check 0=true := by decide +kernel
theorem at4 : check 4=true := by decide +kernel
theorem at8 : check 8=true := by decide +kernel

end Erdos556External.Odd28StrongFiveLeafChecks
