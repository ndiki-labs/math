module
import all Odd28CreditChecksLate
namespace Erdos556External.Odd28CreditChecks
open FiniteBooleanRows Odd28LateRows
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

theorem row88 : slice 990 11 creditCell 88=true := by
  apply build
  intro t lo hi
  change t<26 at hi
  have top : row 28 204 24 false=true := by decide +kernel
  by_cases within : t≤24
  · exact descend within top _
  have equal : t=25 := by omega
  subst t
  decide +kernel

theorem row89 : slice 990 11 creditCell 89=true := by
  apply build
  intro t lo hi
  change t<26 at hi
  have top : row 28 205 24 false=true := by decide +kernel
  by_cases within : t≤24
  · exact descend within top _
  have equal : t=25 := by omega
  subst t
  decide +kernel

end Erdos556External.Odd28CreditChecks
