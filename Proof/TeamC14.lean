module
import all TeamC14Framework
import all TeamC14CutLedger
import all TeamC14CloseDetour

namespace Erdos556External.TeamC14
open Erdos556
set_option autoImplicit false

theorem ramsey : RamseyProperty 14 53 :=
  TeamC14Ramsey.from_profile TeamC14CutAssembly.engine TeamC14CutBands.profile
    (by intro s; rfl) (by intro s; rfl) TeamC14CloseDetour.close

theorem annexA : AnnexA 14 53 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 14 r ∧ r≤53 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC14
