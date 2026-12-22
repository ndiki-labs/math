module
import all C15Palette
import all C15FortyThree
import all TeamC15Triangle

namespace Erdos556External.TeamC15
open Erdos556
set_option autoImplicit false
set_option maxHeartbeats 1400000

theorem ramsey : RamseyProperty 15 57 :=
  C15End.go (fun F a b no => C15FortyThree.limit F a b no) (@TeamC15Triangle.cycle_of_triangle)

theorem annexA : AnnexA 15 57 := (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 15 r ∧ r≤57 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC15
