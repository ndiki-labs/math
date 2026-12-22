module
import all TeamC73Assembly
import all Odd36AdvanceBundle
import all OddFourDetour14
import all Odd36FiveDetour
import all Odd36SixDetour
import all OddTriangleSixDeparture12

/-! Private Erdős #556 collaboration under Christian Hissibini.
The exact Ramsey statement and its two consumers at length 73. -/
namespace Erdos556External.TeamC73

open Erdos556
set_option autoImplicit false

private theorem short : Odd36CloseDetour14.ShortDetours := by
  intro V _ δ p q G minimum density stock long cases P Q apart
  rcases cases with rfl|rfl|rfl
  · exact OddFourDetour14.extend G minimum density long P Q apart
  · exact Odd36FiveDetour.extend G minimum density stock long P Q apart
  exact Odd36SixDetour.extend G minimum density stock long P Q apart

theorem ramsey : RamseyProperty 73 289 :=
  TeamC73Assembly.ramsey
    (Odd36AdvanceBundle.build short OddTriangleSixDeparture12.extend)

theorem annexA : AnnexA 73 289 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r, IsCycleRamseyNumber 73 r ∧ r≤289 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC73
