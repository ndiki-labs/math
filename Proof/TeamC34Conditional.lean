module
import all TeamC34Ramsey
import all TeamC34Ordinary
import all TeamC34FixedSchedule
import all TeamC34SplitPaid
import all TeamC34LocalPaid
import all TeamC34Seeds
import all C36BicycleGrowth
import all C34ShortConnectivity
import all C36ShortConnectivity18

/-! The C36 profile, seeds, cuts, and short extension leave the four
weak ordinary detour lengths as the remaining assumptions. -/
namespace Erdos556External.TeamC34Conditional

open Erdos556
set_option autoImplicit false

private theorem cutEngine : TeamC34Core.CutEngine := by
  intro n G A S B once noCross f s d degree left right rawA rawB avoid certificate
  exact TeamC34CutCheck.actual TeamC34CutCheck.anchorEngine TeamC34SplitPaid.engine
    TeamC34LocalPaid.engine G A S B once noCross degree left right rawA rawB avoid certificate

private theorem short : TeamC34Bicycle.Short := by
  classical
  intro V _ G δ p links margin T B minimum stock marginFloor dense connected short
  apply C36BicycleGrowth.fixed_base T B
  rcases short with ⟨roof,linksFloor⟩|⟨roof,denser,pathCut⟩
  · exact C34ShortConnectivity.extend _ minimum stock marginFloor dense linksFloor connected
      B.standardDeleted B.long roof
  exact C36ShortConnectivity18.extend_of_cut _ minimum denser marginFloor dense pathCut connected
    B.standardDeleted B.long roof

theorem ramsey_from_weak_detours (weak : TeamC34Ordinary.ShortDetours) : RamseyProperty 34 133 := by
  obtain ⟨schedule,degreeEq,linksEq⟩ := TeamC34FixedSchedule.schedule
  exact TeamC34Ramsey.from_schedule cutEngine short (TeamC34Ordinary.close weak)
    TeamC34Seeds.order66 TeamC34Seeds.order67 schedule
    (by rw [degreeEq,linksEq];exact TeamC34FixedSchedule.rowBudget)

#print axioms ramsey_from_weak_detours

end Erdos556External.TeamC34Conditional
