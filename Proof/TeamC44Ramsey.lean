module

import all TeamC44Core
import all TeamC44Rows
import all TeamC44Bicycle
import all Erdos556.RamseyBridge

/-! Private Erdős #556 collaboration under Christian Hissibini.
The order-173 Ramsey root from the certified order profile. -/
namespace Erdos556External.TeamC44Ramsey

open SimpleGraph Erdos556 Erdos556.OddWindows
open ActualCoreComponents Even47Numerics TwoPathExtension
set_option autoImplicit false

theorem from_schedule (cut : TeamC44Core.CutEngine)
    (shortAdvance : TeamC44Bicycle.Short) (ordinaryClose : TeamC44Bicycle.Closer)
    (cap86 : TeamC44Core.GraphCap 86 1827) (cap87 : TeamC44Core.GraphCap 87 1850)
    (schedule : TeamC44Rows.Schedule 22) : RamseyProperty 44 173 := by
  classical
  change RamseyProperty (2*22) (order 22)
  intro colour symmetric
  by_contra absence
  obtain ⟨c,K,triangle,closing⟩ :=
    TeamC44Core.recruit rfl cap86 cap87
      schedule.core colour symmetric absence
  let V := {v : Fin (order 22) // v∈K.vertices}
  let δ := schedule.core.degree K.vertices.length
  let links := schedule.core.links K.vertices.length
  have size : Fintype.card V=K.vertices.length := family_order K.vertices K.distinct
  have orderLower : 4*22-2<Fintype.card V := by rw [size];exact K.lower
  have plan : C44CyclicOrderNumbers.OrderPlan (Fintype.card V) δ links := by
    rw [size]
    exact schedule.plans K.vertices.length K.lower K.upper K.regular
  have minimum (v : V) : δ≤degree K.graph.Adj v := by
    have reference := family_degree (RamseyC9.colourGraph colour symmetric c) K.vertices K.distinct v
    have degreeEq : degree K.graph.Adj v=(RamseyC9.colourGraph colour symmetric c).degreeIn K.vertices v.val := by
      refine Eq.trans ?_ reference
      exact Fintype.card_congr (Equiv.refl _)
    rw [degreeEq]
    exact K.degree v.val v.property
  have cycle := TeamC44Bicycle.cycle_of_triangle K.graph shortAdvance ordinaryClose
    plan minimum orderLower (TeamC44Core.Core.connected_after_deletion (by decide) cut K) triangle closing
  exact absence (K.cycle_to_colour cycle)

#print axioms from_schedule

end Erdos556External.TeamC44Ramsey
