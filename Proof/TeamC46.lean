module
import all TeamC46Ramsey
import all TeamC46Data
import all TeamC46SplitPaid
import all TeamC46LocalPaid
import all TeamC46CrossingPaid
import all TeamC46Cap90
import all TeamC46Base

/-! The C46 Ramsey bound and its least-order consequence. -/
namespace Erdos556External.TeamC46

open Erdos556
set_option autoImplicit false

private theorem cutEngine : TeamC46Core.CutEngine := by
  intro n G A S B once noCross f s d degree left right rawA rawB avoid certificate
  exact TeamC46CutCheck.actual TeamC46CutCheck.anchorEngine TeamC46SplitPaid.engine
    TeamC46LocalPaid.engine TeamC46CrossingPaid.engine G A S B once noCross degree
      left right rawA rawB avoid certificate

theorem ramsey : RamseyProperty 46 181 := by
  obtain ⟨schedule⟩ := TeamC46Data.profile
  exact TeamC46Ramsey.from_schedule cutEngine TeamC46Cap90.exceptional_cap
    TeamC46Base.exceptional_cap schedule

theorem annexA : AnnexA 46 181 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 46 r ∧ r≤181 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order

end Erdos556External.TeamC46
