module
import all Odd28CreditChecks
namespace Erdos556External.Odd28CreditChecks
open FiniteBooleanRows
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

theorem row78 : slice 990 11 creditCell 78=true := by decide +kernel
theorem row79 : slice 990 11 creditCell 79=true := by decide +kernel

end Erdos556External.Odd28CreditChecks
