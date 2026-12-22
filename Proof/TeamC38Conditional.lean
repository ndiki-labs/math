module
import all TeamC38Ramsey
import all TeamC38FixedSchedule
import all TeamC38SplitPaid
import all TeamC38LocalPaid
import all TeamC38Cap74
import all TeamC38Base

namespace Erdos556External.TeamC38Conditional
open Erdos556
set_option autoImplicit false

private theorem cutEngine : TeamC38Core.CutEngine := by
  intro n G A S B once noCross f s d degree left right rawA rawB avoid certificate
  exact TeamC38CutCheck.actual TeamC38CutCheck.anchorEngine TeamC38SplitPaid.engine
    TeamC38LocalPaid.engine G A S B once noCross degree left right rawA rawB avoid certificate

theorem ramsey_of_detours (ordinaryClose : TeamC38Bicycle.Closer) : RamseyProperty 38 149 := by
  obtain ⟨schedule,degreeEq,linksEq⟩ := TeamC38FixedSchedule.schedule
  exact TeamC38Ramsey.from_schedule cutEngine TeamC38Bicycle.short ordinaryClose
    TeamC38Cap74.exceptional_cap TeamC38Base.exceptional_cap schedule
    (by rw [degreeEq,linksEq];exact TeamC38FixedSchedule.budget)

theorem annexA_of_detours (ordinaryClose : TeamC38Bicycle.Closer) : AnnexA 38 149 :=
  (annexA_iff_ramseyProperty (by decide)).mpr (ramsey_of_detours ordinaryClose)

theorem least_order_of_detours (ordinaryClose : TeamC38Bicycle.Closer) :
    ∃ r : Nat,IsCycleRamseyNumber 38 r ∧ r≤149 :=
  leastCycleRamseyOrder (ramsey_of_detours ordinaryClose)

#print axioms ramsey_of_detours
#print axioms annexA_of_detours
#print axioms least_order_of_detours
end Erdos556External.TeamC38Conditional
