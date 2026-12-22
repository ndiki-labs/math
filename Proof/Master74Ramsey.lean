module
import all Master74ActualCore
import all Erdos556External.EvenAdaptiveBicycle
import all Erdos556External.EvenAdaptiveProfileRows
import all Erdos556.RamseyBridge

/-! Christian Hissibini, private candidate. Use the schedule at
the order of the actual induced graph and close the colour cycle. -/
namespace Erdos556External.Master74Ramsey

open SimpleGraph Erdos556 Erdos556.OddWindows
open ActualCoreComponents Even47Numerics TwoPathExtension
set_option autoImplicit false

theorem ramsey_half {k : Nat} (large : 37≤k) (schedule : EvenAdaptiveProfileRows.Schedule k) :
    RamseyProperty (2*k) (4*(2*k)-3) := by
  classical
  have ambient : 4*(2*k)-3=order k := by unfold order;omega
  rw [ambient]
  intro colour symmetric
  by_contra absence
  obtain ⟨c,K,triangle,closing⟩ := Master74ActualCore.recruit large schedule.core colour symmetric absence
  let V := {v : Fin (order k) // v∈K.vertices}
  let δ := schedule.core.degree K.vertices.length
  let links := schedule.core.links K.vertices.length
  have size : Fintype.card V=K.vertices.length := family_order K.vertices K.distinct
  have orderLower : 4*k-2<Fintype.card V := by rw [size];exact K.lower
  have plan : EvenAdaptiveDetourNumbers.OrderPlan k (Fintype.card V) δ links := by
    rw [size]
    exact schedule.plans K.vertices.length K.lower K.upper
  have minimum (v : V) : δ≤degree K.graph.Adj v := by
    have reference := family_degree (RamseyC9.colourGraph colour symmetric c) K.vertices K.distinct v
    have degreeEq : degree K.graph.Adj v=(RamseyC9.colourGraph colour symmetric c).degreeIn K.vertices v.val := by
      refine Eq.trans ?_ reference
      exact Fintype.card_congr (Equiv.refl _)
    rw [degreeEq]
    exact K.degree v.val v.property
  have cycle := EvenAdaptiveBicycle.cycle_of_triangle K.graph large plan minimum orderLower
    (K.connected_after_deletion large) triangle closing
  exact absence (K.cycle_to_colour cycle)

theorem annexA_from_schedule (n : Nat) (lower : 74≤n) (even : n%2=0)
    (candidate : Nonempty (EvenAdaptiveProfileRows.Schedule (n/2))) : AnnexA n (4*n-3) := by
  obtain ⟨schedule⟩ := candidate
  have exactLength : 2*(n/2)=n := by omega
  have result := ramsey_half (by omega : 37≤n/2) schedule
  rw [exactLength] at result
  exact (annexA_iff_ramseyProperty (by omega)).mpr result

#print axioms ramsey_half
#print axioms annexA_from_schedule

end Erdos556External.Master74Ramsey
