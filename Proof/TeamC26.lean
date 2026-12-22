module
import all TeamC26Ramsey
import all TeamC26CutAssembly
import all TeamC26CutBands
import all TeamC26CloseDetour
import all C26LongWithHistorical

namespace Erdos556External.TeamC26
open Erdos556
set_option autoImplicit false

theorem ramsey : RamseyProperty 26 101 :=
  TeamC26Ramsey.from_profile TeamC26CutAssembly.engine TeamC26CutBands.profile
    (by intro s; rfl) (by intro s; rfl) TeamC26CloseDetour.close C26LongWithHistorical.extend

theorem annexA : AnnexA 26 101 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 26 r ∧ r≤101 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC26
