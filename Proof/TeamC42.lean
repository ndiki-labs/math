module
import all TeamC42Ramsey
import all TeamC42FixedSchedule
import all TeamC42Ordinary
import all TeamC42SplitPaid
import all TeamC42LocalPaid
import all TeamC42CrossingPaid
import all TeamC42Cap82
import all TeamC42Base
import all Even21StrongFiveDetour

/-! The C46 Ramsey bound and its least-order consequence. -/
namespace Erdos556External.TeamC42

open Erdos556
set_option autoImplicit false

private theorem cutEngine : TeamC42Core.CutEngine := by
  intro n G A S B once noCross f s d degree left right rawA rawB avoid certificate
  exact TeamC42CutCheck.actual TeamC42CutCheck.anchorEngine TeamC42SplitPaid.engine
    TeamC42LocalPaid.engine TeamC42CrossingPaid.engine G A S B once noCross degree
      left right rawA rawB avoid certificate

theorem ramsey : RamseyProperty 42 165 := by
  obtain ⟨schedule,degreeEq,linksEq⟩ := TeamC42FixedSchedule.schedule
  exact TeamC42Ramsey.from_schedule cutEngine TeamC42Ordinary.short
    (TeamC42Ordinary.close Even21StrongFiveDetour.extend) TeamC42Cap82.exceptional_cap
    TeamC42Base.exceptional_cap schedule
    (by rw [degreeEq,linksEq];exact TeamC42FixedSchedule.budget)
    (by rw [degreeEq,linksEq];exact TeamC42FixedSchedule.weakLinks)

theorem annexA : AnnexA 42 165 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 42 r ∧ r≤165 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order

end Erdos556External.TeamC42
