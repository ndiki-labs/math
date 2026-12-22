module
import all TeamC32Ramsey
import all TeamC32ShortGeometry

namespace Erdos556External.TeamC32
open Erdos556
set_option autoImplicit false

private theorem shorten : TeamC32CloseDetour.Shortener := by
  intro V _ s d links p q G minimum size row network plan pLong roof qLong
    P Q apart i j gap near enter leave absent tooLong
  have density := row.density
  have stock := row.degree
  obtain ⟨r,lower,length,R,start,finish,fresh⟩ :=
    C32ShortenEight.shorten_eight G minimum (by omega) (by omega) pLong roof P Q qLong apart absent
  exact ⟨r,lower,by omega,R,start,finish,fresh⟩

theorem ramsey : RamseyProperty 32 125 :=
  TeamC32Ramsey.from_closer (TeamC32CloseDetour.close shorten TeamC32ShortGeometry.short)

theorem annexA : AnnexA 32 125 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 32 r ∧ r≤125 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC32
