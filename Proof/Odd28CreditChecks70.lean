module
import all Odd28CreditChecks
namespace Erdos556External.Odd28CreditChecks
open FiniteBooleanRows
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

theorem row70 : slice 990 11 creditCell 70=true := by decide +kernel
theorem row71 : slice 990 11 creditCell 71=true := by decide +kernel
theorem row72 : slice 990 11 creditCell 72=true := by decide +kernel
theorem row73 : slice 990 11 creditCell 73=true := by decide +kernel

end Erdos556External.Odd28CreditChecks
