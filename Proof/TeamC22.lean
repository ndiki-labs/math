module
import all TeamC22Ramsey
import all TeamC22CutAssembly
import all TeamC22CutBands
import all TeamC22CloseDetour
import all C22LongWithHistorical

namespace Erdos556External.TeamC22
open Erdos556
set_option autoImplicit false

theorem ramsey : RamseyProperty 22 85 :=
  TeamC22Ramsey.from_profile TeamC22CutAssembly.engine TeamC22CutBands.profile
    (by intro s; rfl) (by intro s; rfl) TeamC22CloseDetour.close C22LongWithHistorical.extend

theorem annexA : AnnexA 22 85 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 22 r ∧ r≤85 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC22
