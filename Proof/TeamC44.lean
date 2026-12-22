module
import all TeamC44Ramsey
import all TeamC44Data
import all TeamC44SplitPaid
import all TeamC44LocalPaid
import all TeamC44CrossingPaid
import all TeamC44Cap86
import all TeamC44Base
import all Even22OrdinaryShort

/-! The C46 Ramsey bound and its least-order consequence. -/
namespace Erdos556External.TeamC44

open Erdos556
set_option autoImplicit false

private theorem cutEngine : TeamC44Core.CutEngine := by
  intro n G A S B once noCross f s d degree left right rawA rawB avoid certificate
  exact TeamC44CutCheck.actual TeamC44CutCheck.anchorEngine TeamC44SplitPaid.engine
    TeamC44LocalPaid.engine TeamC44CrossingPaid.engine G A S B once noCross degree
      left right rawA rawB avoid certificate

private theorem shortEngine : TeamC44Bicycle.Short := by
  intro V _ δ p G minimum floor margin stock low high P
  exact Even22OrdinaryShort.ordinary_advance G minimum floor margin stock P low high

private theorem closeEngine : TeamC44Bicycle.Closer := by
  intro V _ δ p q span G minimum floor margin stock low high long P Q apart longer i j gap near enter leave
  exact Even22OrdinaryShort.ordinaryClose G minimum floor margin stock low high long P Q apart longer
    i j gap near enter leave

theorem ramsey : RamseyProperty 44 173 := by
  obtain ⟨schedule⟩ := TeamC44Data.profile
  exact TeamC44Ramsey.from_schedule cutEngine shortEngine closeEngine TeamC44Cap86.exceptional_cap
    TeamC44Base.exceptional_cap schedule

theorem annexA : AnnexA 44 173 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 44 r ∧ r≤173 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order

end Erdos556External.TeamC44
