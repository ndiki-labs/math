module
import all Odd25Six
import all OddTightExterior
import all TeamC25Triangle

namespace Erdos556External.TeamC25
open Erdos556
set_option autoImplicit false
set_option maxHeartbeats 1400000

theorem ramsey : RamseyProperty 25 97 :=
  Odd25SixEnd.go (m:=12) (by decide) (by decide)
    (fun F a b no => OddTightExterior.limit (by decide) F a b no)
    (@TeamC25Triangle.cycle_of_triangle)

theorem annexA : AnnexA 25 97 := (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 25 r ∧ r≤97 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC25
