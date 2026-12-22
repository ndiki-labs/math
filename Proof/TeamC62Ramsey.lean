module

import all TeamC62Core
import all TeamC62Rows
import all TeamC62Bicycle
import all TeamC62Cap122
import all Erdos556.RamseyBridge

/-! Private Erdős #556 collaboration under Christian Hissibini.
The order-245 Ramsey root from the certified order profile. -/
namespace Erdos556External.TeamC62Ramsey

open SimpleGraph Erdos556 Erdos556.OddWindows
open ActualCoreComponents Even47Numerics TwoPathExtension
set_option autoImplicit false

theorem from_schedule (schedule : TeamC62Rows.Schedule 31) : RamseyProperty 62 245 := by
  classical
  change RamseyProperty (2*31) (order 31)
  intro colour symmetric
  by_contra absence
  obtain ⟨c,K,triangle,closing⟩ :=
    TeamC62Core.recruit rfl TeamC62Cap122.exceptional_cap TeamC62Base.exceptional_cap
      schedule.core colour symmetric absence
  let V := {v : Fin (order 31) // v∈K.vertices}
  let δ := schedule.core.degree K.vertices.length
  let links := schedule.core.links K.vertices.length
  have size : Fintype.card V=K.vertices.length := family_order K.vertices K.distinct
  have orderLower : 4*31-2<Fintype.card V := by rw [size];exact K.lower
  have plan : C62ChargedDetourNumbers.OrderPlan 31 (Fintype.card V) δ links := by
    rw [size]
    exact schedule.plans K.vertices.length K.lower K.upper K.regular
  have minimum (v : V) : δ≤degree K.graph.Adj v := by
    have reference := family_degree (RamseyC9.colourGraph colour symmetric c) K.vertices K.distinct v
    have degreeEq : degree K.graph.Adj v=(RamseyC9.colourGraph colour symmetric c).degreeIn K.vertices v.val := by
      refine Eq.trans ?_ reference
      exact Fintype.card_congr (Equiv.refl _)
    rw [degreeEq]
    exact K.degree v.val v.property
  have cycle := TeamC62Bicycle.cycle_of_triangle K.graph (by decide : 31≤31)
    plan minimum orderLower (K.connected_after_deletion (by decide)) triangle closing
  exact absence (K.cycle_to_colour cycle)

#print axioms from_schedule

end Erdos556External.TeamC62Ramsey
