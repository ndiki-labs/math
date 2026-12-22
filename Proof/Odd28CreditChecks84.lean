module
import all Odd28CreditChecksLate
namespace Erdos556External.Odd28CreditChecks
open FiniteBooleanRows Odd28LateRows
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

theorem row84 : slice 990 11 creditCell 84=true := by
  apply build
  intro t lo hi
  change t<26 at hi
  have top : row 28 200 24 false=true := by decide +kernel
  by_cases within : t≤24
  · exact descend within top _
  have equal : t=25 := by omega
  subst t
  decide +kernel

theorem row85 : slice 990 11 creditCell 85=true := by
  apply build
  intro t lo hi
  change t<26 at hi
  have top : row 28 201 24 false=true := by decide +kernel
  by_cases within : t≤24
  · exact descend within top _
  have equal : t=25 := by omega
  subst t
  decide +kernel

theorem row86 : slice 990 11 creditCell 86=true := by
  apply build
  intro t lo hi
  change t<25 at hi
  have top : row 28 202 24 false=true := by decide +kernel
  by_cases within : t≤24
  · exact descend within top _
  omega

theorem row87 : slice 990 11 creditCell 87=true := by
  apply build
  intro t lo hi
  change t<26 at hi
  have top : row 28 203 24 false=true := by decide +kernel
  by_cases within : t≤24
  · exact descend within top _
  have equal : t=25 := by omega
  subst t
  decide +kernel

end Erdos556External.Odd28CreditChecks
