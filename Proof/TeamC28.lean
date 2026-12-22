module
import all TeamC28Ramsey
import all TeamC28CutAssembly
import all TeamC28CutBandAll
import all TeamC28CloseDetour

namespace Erdos556External.TeamC28
open Erdos556
set_option autoImplicit false

theorem ramsey : RamseyProperty 28 109 :=
  TeamC28Ramsey.from_profile TeamC28CutAssembly.engine TeamC28CutBandAll.profile
    (by intro s; rfl) (by intro s; rfl) TeamC28CloseDetour.close

theorem annexA : AnnexA 28 109 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 28 r ∧ r≤109 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC28
