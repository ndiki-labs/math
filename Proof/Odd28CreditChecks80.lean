module
import all Odd28CreditChecksLate
namespace Erdos556External.Odd28CreditChecks
open FiniteBooleanRows Odd28LateRows
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

theorem row80 : slice 990 11 creditCell 80=true := by
  apply build
  intro t lo hi
  change t<26 at hi
  have top : row 28 196 23 false=true := by decide +kernel
  by_cases within : t≤23
  · exact descend within top _
  have equal : t=24 ∨ t=25 := by omega
  rcases equal with rfl|rfl <;> decide +kernel

theorem row81 : slice 990 11 creditCell 81=true := by
  apply build
  intro t lo hi
  change t<26 at hi
  have top : row 28 197 23 false=true := by decide +kernel
  by_cases within : t≤23
  · exact descend within top _
  have equal : t=24 ∨ t=25 := by omega
  rcases equal with rfl|rfl <;> decide +kernel

theorem row82 : slice 990 11 creditCell 82=true := by
  apply build
  intro t lo hi
  change t<25 at hi
  have top : row 28 198 23 false=true := by decide +kernel
  by_cases within : t≤23
  · exact descend within top _
  have equal : t=24 := by omega
  subst t
  decide +kernel

theorem row83 : slice 990 11 creditCell 83=true := by
  apply build
  intro t lo hi
  change t<26 at hi
  have top : row 28 199 23 false=true := by decide +kernel
  by_cases within : t≤23
  · exact descend within top _
  have equal : t=24 ∨ t=25 := by omega
  rcases equal with rfl|rfl <;> decide +kernel

end Erdos556External.Odd28CreditChecks
