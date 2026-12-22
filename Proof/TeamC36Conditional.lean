module
import all TeamC36Ramsey
import all TeamC36Ordinary
import all TeamC36FixedSchedule
import all TeamC36SplitPaid
import all TeamC36LocalPaid
import all TeamC36Seeds
import all C36BicycleGrowth
import all C36ShortConnectivity
import all C36ShortConnectivity18

/-! The C36 profile, seeds, cuts, and short extension leave the four
weak ordinary detour lengths as the remaining assumptions. -/
namespace Erdos556External.TeamC36Conditional

open Erdos556
set_option autoImplicit false

private theorem cutEngine : TeamC36Core.CutEngine := by
  intro n G A S B once noCross f s d degree left right rawA rawB avoid certificate
  exact TeamC36CutCheck.actual TeamC36CutCheck.anchorEngine TeamC36SplitPaid.engine
    TeamC36LocalPaid.engine G A S B once noCross degree left right rawA rawB avoid certificate

private theorem short : TeamC36Bicycle.Short := by
  classical
  intro V _ G δ p links margin T B minimum stock marginFloor dense connected short
  apply C36BicycleGrowth.fixed_base T B
  rcases short with ⟨roof,linksFloor⟩|⟨roof,denser,pathCut⟩
  · exact C36ShortConnectivity.extend _ minimum stock marginFloor dense linksFloor connected
      B.standardDeleted B.long roof
  exact C36ShortConnectivity18.extend_of_cut _ minimum denser marginFloor dense pathCut connected
    B.standardDeleted B.long roof

theorem ramsey_from_weak_detours (weak : TeamC36Ordinary.WeakDetours) : RamseyProperty 36 141 := by
  obtain ⟨schedule,degreeEq,linksEq⟩ := TeamC36FixedSchedule.schedule
  exact TeamC36Ramsey.from_schedule cutEngine short (TeamC36Ordinary.close weak)
    TeamC36Seeds.order70 TeamC36Seeds.order71 schedule
    (by rw [degreeEq,linksEq];exact TeamC36FixedSchedule.rowBudget)

#print axioms ramsey_from_weak_detours

end Erdos556External.TeamC36Conditional
