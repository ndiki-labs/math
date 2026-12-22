module
import all Odd28CreditChecks
namespace Erdos556External.Odd28CreditChecks
open FiniteBooleanRows
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

theorem row00 : slice 990 11 creditCell 0=true := by decide +kernel
theorem row01 : slice 990 11 creditCell 1=true := by decide +kernel
theorem row02 : slice 990 11 creditCell 2=true := by decide +kernel
theorem row03 : slice 990 11 creditCell 3=true := by decide +kernel
theorem row04 : slice 990 11 creditCell 4=true := by decide +kernel
theorem row05 : slice 990 11 creditCell 5=true := by decide +kernel
theorem row06 : slice 990 11 creditCell 6=true := by decide +kernel
theorem row07 : slice 990 11 creditCell 7=true := by decide +kernel
theorem row08 : slice 990 11 creditCell 8=true := by decide +kernel
theorem row09 : slice 990 11 creditCell 9=true := by decide +kernel

end Erdos556External.Odd28CreditChecks
