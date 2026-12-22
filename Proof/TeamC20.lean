module
import all TeamC20Ramsey
import all TeamC20CutAssembly
import all TeamC20CutBands
import all TeamC20CloseDetour
import all C20LongWithHistorical

namespace Erdos556External.TeamC20
open Erdos556
set_option autoImplicit false

theorem ramsey : RamseyProperty 20 77 :=
  TeamC20Ramsey.from_profile TeamC20CutAssembly.engine TeamC20CutBands.profile
    (by intro s; rfl) (by intro s; rfl) TeamC20CloseDetour.close C20LongWithHistorical.extend

theorem annexA : AnnexA 20 77 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 20 r ∧ r≤77 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC20
