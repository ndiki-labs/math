module
import all C5DegreeSixThreeZerosSixIsolates
import all C5DegreeSixLastProfile
import all C5DegreeSeven
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamC5

open Erdos556
set_option autoImplicit false

theorem ramsey : RamseyProperty 5 17 := by
  classical
  intro colour symmetric
  by_contra avoid
  obtain ⟨_, _, _, _, dense, cycleFree, _, _, noMatching, maxDegree, v, degree⟩ :=
    C5DegreeSeven.recruit colour symmetric avoid
  obtain ⟨three, six⟩ := C5DegreeSixLastProfile.at_maximum _ v cycleFree dense noMatching maxDegree degree
  exact C5DegreeSixThreeZerosSixIsolates.excluded _ v cycleFree dense noMatching maxDegree degree three six

theorem annexA : AnnexA 5 17 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 5 r ∧ r ≤ 17 :=
  leastCycleRamseyOrder ramsey

#print axioms ramsey
#print axioms annexA
#print axioms least_order

end Erdos556External.TeamC5
