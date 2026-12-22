module
import all TeamC30Ramsey
import all TeamC30CutAssembly
import all TeamC30CutData
import all TeamC30RemainingDetours

namespace Erdos556External.TeamC30
open Erdos556
set_option autoImplicit false

theorem ramsey : RamseyProperty 30 117 :=
  TeamC30Ramsey.from_profile TeamC30CutAssembly.engine TeamC30CutData.profile
    (by intro s; rfl) (by intro s; rfl)
    (TeamC30CloseDetour.close TeamC30ShortGeometry.shorten
      (TeamC30ShortGeometry.short TeamC30RemainingDetours.geometric))

theorem annexA : AnnexA 30 117 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 30 r ∧ r≤117 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC30
