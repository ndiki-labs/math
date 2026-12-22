module

import all TeamC48Core
import all TeamC48Rows
import all TeamC48Bicycle
import all Erdos556.RamseyBridge

/-! Private Erdős #556 collaboration under Christian Hissibini.
The order-189 Ramsey root from the certified order profile. -/
namespace Erdos556External.TeamC48Ramsey

open SimpleGraph Erdos556 Erdos556.OddWindows
open ActualCoreComponents Even47Numerics TwoPathExtension
set_option autoImplicit false

theorem from_schedule (split : TeamC48CutCheck.SplitEngine)
    (cap94 : TeamC48Core.GraphCap 94 2185) (cap95 : TeamC48Core.GraphCap 95 2210)
    (schedule : TeamC48Rows.Schedule 24) : RamseyProperty 48 189 := by
  classical
  change RamseyProperty (2*24) (order 24)
  intro colour symmetric
  by_contra absence
  obtain ⟨c,K,triangle,closing⟩ :=
    TeamC48Core.recruit rfl cap94 cap95
      schedule.core colour symmetric absence
  let V := {v : Fin (order 24) // v∈K.vertices}
  let δ := schedule.core.degree K.vertices.length
  let links := schedule.core.links K.vertices.length
  have size : Fintype.card V=K.vertices.length := family_order K.vertices K.distinct
  have orderLower : 4*24-2<Fintype.card V := by rw [size];exact K.lower
  have plan : C48CyclicOrderNumbers.OrderPlan (Fintype.card V) δ links := by
    rw [size]
    exact schedule.plans K.vertices.length K.lower K.upper K.regular
  have minimum (v : V) : δ≤degree K.graph.Adj v := by
    have reference := family_degree (RamseyC9.colourGraph colour symmetric c) K.vertices K.distinct v
    have degreeEq : degree K.graph.Adj v=(RamseyC9.colourGraph colour symmetric c).degreeIn K.vertices v.val := by
      refine Eq.trans ?_ reference
      exact Fintype.card_congr (Equiv.refl _)
    rw [degreeEq]
    exact K.degree v.val v.property
  have cycle := TeamC48Bicycle.cycle_of_triangle K.graph
    plan minimum orderLower (TeamC48Core.Core.connected_after_deletion (by decide) split K) triangle closing
  exact absence (K.cycle_to_colour cycle)

#print axioms from_schedule

end Erdos556External.TeamC48Ramsey
