module
import all TeamC97
import all TeamC99

namespace Erdos556External.TeamOdd97To99

open Erdos556
set_option autoImplicit false

theorem ramsey97 : RamseyProperty 97 385 := TeamC97.ramsey
theorem annex97 : AnnexA 97 385 := TeamC97.annexA
theorem least97 : ∃ r, IsCycleRamseyNumber 97 r ∧ r≤385 := TeamC97.least_order

#check @ramsey97
#check @annex97
#check @least97
#print axioms ramsey97
#print axioms annex97
#print axioms least97

theorem ramsey99 : RamseyProperty 99 393 := TeamC99.ramsey
theorem annex99 : AnnexA 99 393 := TeamC99.annexA
theorem least99 : ∃ r, IsCycleRamseyNumber 99 r ∧ r≤393 := TeamC99.least_order

#check @ramsey99
#check @annex99
#check @least99
#print axioms ramsey99
#print axioms annex99
#print axioms least99

end Erdos556External.TeamOdd97To99
