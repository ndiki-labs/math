module

import all TeamC52Core
import all TeamC52Rows
import all TeamC52Bicycle
import all TeamC52Cap102
import all Erdos556.RamseyBridge

/-! Private Erdős #556 collaboration under Christian Hissibini.
The order-205 Ramsey root from the certified order profile. -/
namespace Erdos556External.TeamC52Ramsey

open SimpleGraph Erdos556 Erdos556.OddWindows
open ActualCoreComponents Even47Numerics TwoPathExtension
set_option autoImplicit false

theorem from_schedule (schedule : TeamC52Rows.Schedule 26) : RamseyProperty 52 205 := by
  classical
  change RamseyProperty (2*26) (order 26)
  intro colour symmetric
  by_contra absence
  obtain ⟨c,K,triangle,closing⟩ :=
    TeamC52Core.recruit rfl TeamC52Cap102.exceptional_cap TeamC52Base.exceptional_cap
      schedule.core colour symmetric absence
  let V := {v : Fin (order 26) // v∈K.vertices}
  let δ := schedule.core.degree K.vertices.length
  let links := schedule.core.links K.vertices.length
  have size : Fintype.card V=K.vertices.length := family_order K.vertices K.distinct
  have orderLower : 4*26-2<Fintype.card V := by rw [size];exact K.lower
  have plan : C52CyclicDetourNumbers.OrderPlan 26 (Fintype.card V) δ links := by
    rw [size]
    exact schedule.plans K.vertices.length K.lower K.upper K.regular
  have minimum (v : V) : δ≤degree K.graph.Adj v := by
    have reference := family_degree (RamseyC9.colourGraph colour symmetric c) K.vertices K.distinct v
    have degreeEq : degree K.graph.Adj v=(RamseyC9.colourGraph colour symmetric c).degreeIn K.vertices v.val := by
      refine Eq.trans ?_ reference
      exact Fintype.card_congr (Equiv.refl _)
    rw [degreeEq]
    exact K.degree v.val v.property
  have cycle := TeamC52Bicycle.cycle_of_triangle K.graph (by decide : 26≤26)
    plan minimum orderLower (K.connected_after_deletion (by decide)) triangle closing
  exact absence (K.cycle_to_colour cycle)

#print axioms from_schedule

end Erdos556External.TeamC52Ramsey
