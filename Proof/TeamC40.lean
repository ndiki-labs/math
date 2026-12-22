module
import all TeamC40Ramsey
import all TeamC40FixedSchedule
import all TeamC40Ordinary
import all TeamC40SplitPaid
import all TeamC40LocalPaid
import all TeamC40Cap78
import all TeamC40Base
import all Even20FiveDetour6
import all Even20SixDetour6

/-! The C40 Ramsey bound and its least-order consequence. -/
namespace Erdos556External.TeamC40

open Erdos556
set_option autoImplicit false

private theorem cutEngine : TeamC40Core.CutEngine := by
  intro n G A S B once noCross f s d degree left right rawA rawB avoid certificate
  exact TeamC40CutCheck.actual TeamC40CutCheck.anchorEngine TeamC40SplitPaid.engine
    TeamC40LocalPaid.engine G A S B once noCross degree
      left right rawA rawB avoid certificate

theorem ramsey : RamseyProperty 40 157 := by
  obtain ⟨schedule,degreeEq,linksEq⟩ := TeamC40FixedSchedule.schedule
  exact TeamC40Ramsey.from_schedule cutEngine TeamC40Ordinary.short
    (TeamC40Ordinary.close Even20FiveDetour6.extend Even20SixDetour6.extend) TeamC40Cap78.exceptional_cap
    TeamC40Base.exceptional_cap schedule
    (by rw [degreeEq,linksEq];exact TeamC40FixedSchedule.budget)
    (by rw [degreeEq,linksEq];exact TeamC40FixedSchedule.weakLinks)

theorem annexA : AnnexA 40 157 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 40 r ∧ r≤157 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order

end Erdos556External.TeamC40
