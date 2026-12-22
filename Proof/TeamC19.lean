module
import all C19Palette
import all C19FiftyFive
import all TeamC19Triangle

namespace Erdos556External.TeamC19
open Erdos556
set_option autoImplicit false
set_option maxHeartbeats 1400000

theorem ramsey : RamseyProperty 19 73 :=
  C19End.go (fun F a b no => C19FiftyFive.limit F a b no) (@TeamC19Triangle.cycle_of_triangle)

theorem annexA : AnnexA 19 73 := (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 19 r ∧ r≤73 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC19
