module
import all MasterOdd29CycleMixed
import all Odd29ShortOrdinaryMixed
import all Erdos556.RamseyBridge

namespace Erdos556External.MasterTeamC59
open Erdos556
set_option autoImplicit false

theorem ramsey : RamseyProperty 59 233 :=
  MasterOdd29LateDeparture.ramsey MasterOdd29CycleMixed.bipartite
    (MasterOdd29CycleMixed.oracle Odd29ShortOrdinaryMixed.extend Odd29ShortOrdinaryMixed.close)

theorem annexA : AnnexA 59 233 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 59 r ∧ r≤233 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.MasterTeamC59
