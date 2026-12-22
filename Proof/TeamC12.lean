module
import all TeamC12Framework
import all TeamC12CutLedger
import all TeamC12CloseDetour

namespace Erdos556External.TeamC12
open Erdos556
set_option autoImplicit false

theorem ramsey : RamseyProperty 12 45 :=
  TeamC12Ramsey.from_profile TeamC12CutAssembly.engine TeamC12CutBands.profile
    (by intro s; rfl) (by intro s; rfl) TeamC12CloseDetour.close

theorem annexA : AnnexA 12 45 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 12 r ∧ r≤45 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC12
