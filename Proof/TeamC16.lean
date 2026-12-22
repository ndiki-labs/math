module
import all TeamC16Framework
import all TeamC16CutLedger
import all TeamC16CloseDetour

namespace Erdos556External.TeamC16
open Erdos556
set_option autoImplicit false

theorem ramsey : RamseyProperty 16 61 :=
  TeamC16Ramsey.from_profile TeamC16CutAssembly.engine TeamC16CutBands.profile
    (by intro s; rfl) (by intro s; rfl) TeamC16CloseDetour.close

theorem annexA : AnnexA 16 61 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 16 r ∧ r≤61 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC16
