module
import all TeamC10Framework
import all TeamC10CutLedger
import all TeamC10CloseDetour

namespace Erdos556External.TeamC10
open Erdos556
set_option autoImplicit false

theorem ramsey : RamseyProperty 10 37 :=
  TeamC10Ramsey.from_profile TeamC10CutAssembly.engine TeamC10CutBands.profile
    (by intro s; rfl) (by intro s; rfl) TeamC10CloseDetour.close

theorem annexA : AnnexA 10 37 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 10 r ∧ r≤37 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC10
