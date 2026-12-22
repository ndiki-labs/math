module
import all TeamC18Framework
import all TeamC18CutLedger
import all TeamC18CloseDetour

namespace Erdos556External.TeamC18
open Erdos556
set_option autoImplicit false

theorem ramsey : RamseyProperty 18 69 :=
  TeamC18Ramsey.from_profile TeamC18CutAssembly.engine TeamC18CutBands.profile
    (by intro s; rfl) (by intro s; rfl) TeamC18CloseDetour.close (by
      intro V _ s d p q G minimum size P Q apart long schedule
      rcases schedule with old|never
      · exact TeamC32LongDetours.extend G minimum size P Q apart long old
      exact False.elim never)

theorem annexA : AnnexA 18 69 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 18 r ∧ r≤69 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC18
