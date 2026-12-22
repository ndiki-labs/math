module

import all TeamC56Core
import all TeamC56Rows
import all TeamC56Bicycle
import all TeamC56Cap110
import all Erdos556.RamseyBridge

/-! Private Erdős #556 collaboration under Christian Hissibini.
The order-221 Ramsey root from the certified order profile. -/
namespace Erdos556External.TeamC56Ramsey

open SimpleGraph Erdos556 Erdos556.OddWindows
open ActualCoreComponents Even47Numerics TwoPathExtension
set_option autoImplicit false

theorem from_schedule (schedule : TeamC56Rows.Schedule 28) : RamseyProperty 56 221 := by
  classical
  change RamseyProperty (2*28) (order 28)
  intro colour symmetric
  by_contra absence
  obtain ⟨c,K,triangle,closing⟩ :=
    TeamC56Core.recruit rfl TeamC56Cap110.exceptional_cap TeamC56Base.exceptional_cap
      schedule.core colour symmetric absence
  let V := {v : Fin (order 28) // v∈K.vertices}
  let δ := schedule.core.degree K.vertices.length
  let links := schedule.core.links K.vertices.length
  have size : Fintype.card V=K.vertices.length := family_order K.vertices K.distinct
  have orderLower : 4*28-2<Fintype.card V := by rw [size];exact K.lower
  have plan : C56ChargedDetourNumbers.OrderPlan 28 (Fintype.card V) δ links := by
    rw [size]
    exact schedule.plans K.vertices.length K.lower K.upper K.regular
  have minimum (v : V) : δ≤degree K.graph.Adj v := by
    have reference := family_degree (RamseyC9.colourGraph colour symmetric c) K.vertices K.distinct v
    have degreeEq : degree K.graph.Adj v=(RamseyC9.colourGraph colour symmetric c).degreeIn K.vertices v.val := by
      refine Eq.trans ?_ reference
      exact Fintype.card_congr (Equiv.refl _)
    rw [degreeEq]
    exact K.degree v.val v.property
  have cycle := TeamC56Bicycle.cycle_of_triangle K.graph (by decide : 28≤28)
    plan minimum orderLower (K.connected_after_deletion (by decide)) triangle closing
  exact absence (K.cycle_to_colour cycle)

#print axioms from_schedule

end Erdos556External.TeamC56Ramsey
