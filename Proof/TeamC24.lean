module
import all TeamC24Ramsey
import all TeamC24CutAssembly
import all TeamC24CutBands
import all TeamC24CloseDetour
import all C24LongWithHistorical

namespace Erdos556External.TeamC24
open Erdos556
set_option autoImplicit false

theorem ramsey : RamseyProperty 24 93 :=
  TeamC24Ramsey.from_profile TeamC24CutAssembly.engine TeamC24CutBands.profile
    (by intro s; rfl) (by intro s; rfl) TeamC24CloseDetour.close C24LongWithHistorical.extend

theorem annexA : AnnexA 24 93 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 24 r ∧ r≤93 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC24
