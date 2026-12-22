module
import all Odd62EvenBoundaryOnly
import all OddHFSEvenBoundary
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamOdd125127

open Erdos556
set_option autoImplicit false

theorem ramsey125 : RamseyProperty 125 497 :=
  Odd62EvenBoundaryOnly.ramsey125 OddHFSEvenBoundary.boundary125

theorem ramsey127 : RamseyProperty 127 505 :=
  Odd62EvenBoundaryOnly.ramsey127 OddHFSEvenBoundary.boundary127

theorem annex125 : AnnexA 125 497 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey125

theorem annex127 : AnnexA 127 505 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey127

theorem least125 : ∃ r, IsCycleRamseyNumber 125 r ∧ r ≤ 497 :=
  leastCycleRamseyOrder ramsey125

theorem least127 : ∃ r, IsCycleRamseyNumber 127 r ∧ r ≤ 505 :=
  leastCycleRamseyOrder ramsey127

#print axioms ramsey125
#print axioms ramsey127
#print axioms annex125
#print axioms annex127
#print axioms least125
#print axioms least127

end Erdos556External.TeamOdd125127
